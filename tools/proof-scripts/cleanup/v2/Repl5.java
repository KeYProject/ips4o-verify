import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.speclang.Contract;
import org.key_project.key.cli.prove.HeadlessProver;
import java.nio.file.*;
import java.io.*;
import java.util.*;

public class Repl5 {
  static KeYEnvironment<DefaultUserInterfaceControl> env;
  static String pr(Goal g) { return de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices()); }
  static String succ(Goal g, int w) { String s = pr(g); int i = s.lastIndexOf("==>"); s = (i >= 0 ? s.substring(i) : s).replaceAll("\\s+", " "); return s.length() > w ? s.substring(0, w) : s; }
  static boolean selBad = false;
  static int blockedCount = 0;
  static java.util.Map<String, de.uka.ilkd.key.rule.Taclet> removedTaclets = new java.util.HashMap<>();
  static void restoreTaclets(Proof p) { for (Goal g : p.openGoals()) { boolean ch = false; for (var e : removedTaclets.entrySet()) { if (g.ruleAppIndex().tacletIndex().lookup(e.getKey()) == null) { g.ruleAppIndex().tacletIndex().add(e.getValue()); ch = true; } } if (ch) g.ruleAppIndex().clearIndexes(); } }
  static Goal find(Proof p, int id) { for (Goal g : p.openGoals()) if (g.node().serialNr() == id) return g; return null; }
  static void list(Proof p, int w) { System.out.println("OPEN " + p.openGoals().size()); for (Goal g : p.openGoals()) System.out.println("GOAL " + g.node().serialNr() + " " + succ(g, w)); System.out.println("END"); System.out.flush(); }
  public static void main(String[] a) throws Exception {
    env = KeYEnvironment.load(Paths.get(a[0]));
    Proof p; if (a[0].endsWith(".proof")) { p = env.getLoadedProof(); System.out.println("REPLAYRES " + (env.getReplayResult()==null?"null":env.getReplayResult().getStatus()+" errs="+env.getReplayResult().getErrorList().size())); if (env.getReplayResult()!=null) for (Throwable t: env.getReplayResult().getErrorList()) System.out.println("RERR "+String.valueOf(t.getMessage()).split("\n")[0]); } else {
    Contract c = null;
    for (Contract k : env.getServices().getSpecificationRepository().getAllContracts()) if (k.getName().equals(a[1])) c = k;
    if (c == null) { System.out.println("NO CONTRACT"); System.exit(3); }
    p = HeadlessProver.createProof(env, c); }
    System.out.println("READY"); System.out.flush();
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
    StringBuilder cur = new StringBuilder();
    String line; Goal sel = null; int width = 300;
    while ((line = in.readLine()) != null) {
      try {
      if (line.equals("QUIT")) break;
      if (line.startsWith("SAVE ")) { ProofSaver.saveToFile(Paths.get(line.substring(5).trim()), p); System.out.println("SAVED OPEN=" + p.openGoals().size()); System.out.flush(); continue; }
      if (line.startsWith("STRAT ")) { String[] kv = line.substring(6).trim().split("\\s+"); de.uka.ilkd.key.strategy.StrategyProperties sp = p.getSettings().getStrategySettings().getActiveStrategyProperties(); sp.setProperty(kv[0], kv[1]); de.uka.ilkd.key.strategy.JavaStrategy.updateStrategySettings(p, sp); System.out.println("STRAT OK " + p.getSettings().getStrategySettings().getActiveStrategyProperties().getProperty(kv[0])); System.out.println("END"); System.out.flush(); continue; }
      if (line.startsWith("WIDTH ")) { width = Integer.parseInt(line.substring(6).trim()); continue; }
      if (line.startsWith("HIDE ")) {
        // HIDE goal L|R regex   -- hides all top-level formulas on that side matching regex
        String[] q = line.substring(5).split(" ", 3);
        Goal g = find(p, Integer.parseInt(q[0])); boolean left = q[1].equals("L"); java.util.regex.Pattern pat = java.util.regex.Pattern.compile(q[2]);
        de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
        final String tn = left ? "hide_left" : "hide_right";
        int n = 0;
        while (true) {
          org.key_project.prover.sequent.Semisequent ss = left ? g.sequent().antecedent() : g.sequent().succedent();
          org.key_project.prover.sequent.SequentFormula tgt = null;
          for (org.key_project.prover.sequent.SequentFormula f : ss.asList()) {
            String fl = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), env.getServices()).replaceAll("\\s+", " ");
            if (pat.matcher(fl).find()) { tgt = f; break; } }
          if (tgt == null) break;
          org.key_project.prover.sequent.PosInOccurrence pio = new org.key_project.prover.sequent.PosInOccurrence(tgt, org.key_project.logic.PosInTerm.getTopLevel(), left);
          org.key_project.util.collection.ImmutableList<de.uka.ilkd.key.rule.TacletApp> apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, pio, sv);
          if (apps.isEmpty()) break;
          g = g.apply(apps.head().tryToInstantiate(sv)).head(); n++;
        }
        System.out.println("HIDDEN " + n); list(p, width); continue;
      }
      if (line.startsWith("APPAT ")) {
        // APPAT goal taclet L|R formulaRegex ||| subtermRegex  (applies at first subterm whose print matches subtermRegex fully)
        String[] hv = line.substring(6).split(" \\|\\|\\| ", 2);
        String[] q = hv[0].split(" ", 4);
        Goal g = find(p, Integer.parseInt(q[0])); boolean left = q[2].equals("L"); java.util.regex.Pattern pat = java.util.regex.Pattern.compile(q[3]);
        java.util.regex.Pattern sp = java.util.regex.Pattern.compile(hv[1].trim());
        final String tn = q[1];
        org.key_project.prover.sequent.Semisequent ss = left ? g.sequent().antecedent() : g.sequent().succedent();
        de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
        boolean done = false;
        outer:
        for (org.key_project.prover.sequent.SequentFormula f : ss.asList()) {
          String fl = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), env.getServices()).replaceAll("\\s+", " ");
          if (!pat.matcher(fl).find()) continue;
          Deque<org.key_project.logic.PosInTerm> st = new ArrayDeque<>(); st.push(org.key_project.logic.PosInTerm.getTopLevel());
          List<org.key_project.logic.PosInTerm> order = new ArrayList<>();
          while (!st.isEmpty()) { org.key_project.logic.PosInTerm pit = st.pop(); order.add(pit); org.key_project.logic.Term t = pit.getSubTerm(f.formula()); for (int i = t.arity() - 1; i >= 0; i--) st.push(pit.down(i)); }
          for (org.key_project.logic.PosInTerm pit : order) {
            de.uka.ilkd.key.logic.JTerm t = (de.uka.ilkd.key.logic.JTerm) pit.getSubTerm(f.formula());
            String ts = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(t, env.getServices()).replaceAll("\\s+", " ").trim();
            if (!sp.matcher(ts).matches()) continue;
            org.key_project.prover.sequent.PosInOccurrence pio = new org.key_project.prover.sequent.PosInOccurrence(f, pit, left);
            org.key_project.util.collection.ImmutableList<de.uka.ilkd.key.rule.TacletApp> apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, pio, sv);
            for (de.uka.ilkd.key.rule.TacletApp app : apps) {
              List<de.uka.ilkd.key.rule.TacletApp> cands = new ArrayList<>();
              if (app.assumesInstantionsComplete()) cands.add(app); else for (de.uka.ilkd.key.rule.TacletApp ai : app.findIfFormulaInstantiations(g.sequent(), sv)) cands.add(ai);
              for (de.uka.ilkd.key.rule.TacletApp c : cands) { de.uka.ilkd.key.rule.TacletApp a2 = c.tryToInstantiate(sv); if (a2 == null) { System.out.println("DBG noinst " + c.uninstantiatedVars()); continue; } g.apply(a2); done = true; break outer; }
              System.out.println("DBG app found, cands=" + cands.size());
            }
          }
        }
        System.out.println(done ? "APPLIED" : "NOT APPLIED"); list(p, width); continue;
      }

      if (line.startsWith("APPALL ")) {
        // APPALL goal taclet subtermRegex [maxn]  -- apply taclet once at each distinct matching subterm (both sides)
        String[] q = line.substring(7).split(" \\|\\|\\| ");
        String[] h = q[0].trim().split(" ", 2);
        Goal g = find(p, Integer.parseInt(h[0])); String tn0 = h[1].trim(); int onlySide = -1;
        if (tn0.endsWith("@L")) { onlySide = 0; tn0 = tn0.substring(0, tn0.length()-2); } else if (tn0.endsWith("@R")) { onlySide = 1; tn0 = tn0.substring(0, tn0.length()-2); }
        final String tn = tn0;
        java.util.regex.Pattern sp = java.util.regex.Pattern.compile(q[1].trim());
        int maxn = q.length > 2 ? Integer.parseInt(q[2].trim()) : 50;
        de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
        List<Object[]> targets = new ArrayList<>(); java.util.Set<org.key_project.logic.Term> seen = new java.util.HashSet<>();
        for (int side = 0; side < 2; side++) {
          if (onlySide >= 0 && side != onlySide) continue;
          boolean left = side == 0;
          for (org.key_project.prover.sequent.SequentFormula f : (left ? g.sequent().antecedent() : g.sequent().succedent()).asList()) {
            Deque<org.key_project.logic.PosInTerm> st = new ArrayDeque<>(); st.push(org.key_project.logic.PosInTerm.getTopLevel());
            while (!st.isEmpty()) { org.key_project.logic.PosInTerm pit = st.pop(); org.key_project.logic.Term t = pit.getSubTerm(f.formula()); for (int i = t.arity() - 1; i >= 0; i--) st.push(pit.down(i));
              if (seen.contains(t)) continue;
              String ts = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) t, env.getServices()).replaceAll("\\s+", " ").trim();
              if (!sp.matcher(ts).matches()) continue;
              seen.add(t); targets.add(new Object[]{f.formula(), pit, left}); }
          }
        }
        int n = 0;
        boolean readd = removedTaclets.containsKey(tn) && g.ruleAppIndex().tacletIndex().lookup(tn) == null;
        if (readd) { g.ruleAppIndex().tacletIndex().add(removedTaclets.get(tn)); g.ruleAppIndex().clearIndexes(); }
        for (Object[] tg : targets) {
          if (n >= maxn) break;
          boolean left = (Boolean) tg[2]; org.key_project.prover.sequent.SequentFormula f = null;
          for (org.key_project.prover.sequent.SequentFormula f2 : (left ? g.sequent().antecedent() : g.sequent().succedent()).asList()) if (f2.formula().equals(tg[0])) { f = f2; break; }
          if (f == null) continue;
          org.key_project.prover.sequent.PosInOccurrence pio = new org.key_project.prover.sequent.PosInOccurrence(f, (org.key_project.logic.PosInTerm) tg[1], left);
          org.key_project.util.collection.ImmutableList<de.uka.ilkd.key.rule.TacletApp> apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, pio, sv);
          boolean ok = false;
          for (de.uka.ilkd.key.rule.TacletApp app : apps) {
            List<de.uka.ilkd.key.rule.TacletApp> cands = new ArrayList<>();
            if (app.assumesInstantionsComplete()) cands.add(app); else for (de.uka.ilkd.key.rule.TacletApp ai : app.findIfFormulaInstantiations(g.sequent(), sv)) cands.add(ai);
            for (de.uka.ilkd.key.rule.TacletApp c : cands) { de.uka.ilkd.key.rule.TacletApp a2 = c.tryToInstantiate(sv); if (a2 == null) continue; var res = g.apply(a2); g = res.head(); ok = true; break; }
            if (ok) break;
          }
          if (ok) n++;
        }
        if (readd) { var ap2 = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap2 != null) { g.ruleAppIndex().tacletIndex().remove(ap2); g.ruleAppIndex().clearIndexes(); } }
        System.out.println("APPALL " + n + " of " + targets.size()); list(p, width); continue;
      }
      if (line.startsWith("TACLETS ")) {
        String[] q = line.substring(8).trim().split(" ",2); Goal g = find(p, Integer.parseInt(q[0]));
        java.util.Set<String> names = new java.util.TreeSet<>();
        for (var t : g.ruleAppIndex().tacletIndex().allNoPosTacletApps()) { String n = t.taclet().name().toString(); if (n.contains(q[1])) names.add("INIT " + n + " :: " + t.taclet()); }
        System.out.println(names); System.out.println("END"); System.out.flush(); continue;
      }
      if (line.startsWith("NOTACLET ")) {
        String[] nq = line.substring(9).trim().split(" "); String tn = nq[0]; int n = 0;
        Goal only = nq.length > 1 ? find(p, Integer.parseInt(nq[1])) : null;
        for (Goal g : p.openGoals()) { if (nq.length > 1 && g != only) continue; var ap = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap != null) { removedTaclets.put(tn, ap.taclet()); g.ruleAppIndex().tacletIndex().remove(ap); g.ruleAppIndex().clearIndexes(); g.getRuleAppManager().clearCache(); n++; } }
        System.out.println("NOTACLET removed " + n); System.out.println("END"); System.out.flush(); continue;
      }
      if (line.startsWith("DEP ")) {
        // DEP goal L|R formulaRegex ||| subtermRegex [||| nth]
        String[] hv = line.substring(4).split(" \\|\\|\\| ");
        String[] q = hv[0].split(" ", 3);
        Goal g = find(p, Integer.parseInt(q[0])); boolean left = q[1].equals("L"); java.util.regex.Pattern pat = java.util.regex.Pattern.compile(q[2]);
        java.util.regex.Pattern sp = java.util.regex.Pattern.compile(hv[1].trim());
        int nth = hv.length > 2 ? Integer.parseInt(hv[2].trim()) : 0; int cnt = 0;
        org.key_project.prover.sequent.Semisequent ss = left ? g.sequent().antecedent() : g.sequent().succedent();
        de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
        boolean done = false;
        outer2:
        for (org.key_project.prover.sequent.SequentFormula f : ss.asList()) {
          String fl = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), env.getServices()).replaceAll("\\s+", " ");
          if (!pat.matcher(fl).find()) continue;
          Deque<org.key_project.logic.PosInTerm> st = new ArrayDeque<>(); st.push(org.key_project.logic.PosInTerm.getTopLevel());
          List<org.key_project.logic.PosInTerm> order = new ArrayList<>();
          while (!st.isEmpty()) { org.key_project.logic.PosInTerm pit = st.pop(); order.add(pit); org.key_project.logic.Term t = pit.getSubTerm(f.formula()); for (int i = t.arity() - 1; i >= 0; i--) st.push(pit.down(i)); }
          for (org.key_project.logic.PosInTerm pit : order) {
            de.uka.ilkd.key.logic.JTerm t = (de.uka.ilkd.key.logic.JTerm) pit.getSubTerm(f.formula());
            String ts = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(t, env.getServices()).replaceAll("\\s+", " ").trim();
            if (!sp.matcher(ts).matches()) continue;
            org.key_project.prover.sequent.PosInOccurrence pio = new org.key_project.prover.sequent.PosInOccurrence(f, pit, left);
            if (!de.uka.ilkd.key.rule.UseDependencyContractRule.INSTANCE.isApplicable(g, pio)) { System.out.println("DBG dep not applicable at " + ts.substring(0, Math.min(100, ts.length()))); continue; }
            if (cnt++ < nth) continue;
            var app = de.uka.ilkd.key.rule.UseDependencyContractRule.INSTANCE.createApp(pio, sv);
            var steps = de.uka.ilkd.key.rule.UseDependencyContractRule.getSteps(app.getHeapContext(), pio, g.sequent(), sv);
            for (var stp : steps) System.out.println("DBG step " + de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) stp.subTerm(), env.getServices()).replaceAll("\\s+"," "));
            var a1 = app.tryToInstantiate(g);
            if (a1 == null || !a1.complete()) {
              if (steps.isEmpty()) { System.out.println("DBG no steps"); continue; }
              var stp = steps.get(0);
              app = app.setStep(stp); app = app.setAssumesInsts(org.key_project.util.collection.ImmutableList.of(stp)); app = app.tryToInstantiateContract(sv);
              if (app == null || !app.complete()) { System.out.println("DBG dep incomplete2 " + (app==null)); continue; }
            } else app = a1;
            System.out.println("DEP step " + (app.step()==null?"null":de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) app.step().subTerm(), env.getServices()).replaceAll("\\s+"," ")));
            g.apply(app); done = true; break outer2;
          }
        }
        System.out.println(done ? "APPLIED" : "NOT APPLIED"); list(p, width); continue;
      }
      if (line.startsWith("INST ")) {
        // INST goal taclet L|R formulaRegex ||| sv=term ;; sv=term
        String[] hv = line.substring(5).split(" \\|\\|\\| ", 2);
        String[] q = hv[0].split(" ", 4);
        Goal g = find(p, Integer.parseInt(q[0])); boolean left = q[2].equals("L"); java.util.regex.Pattern pat = java.util.regex.Pattern.compile(q[3]);
        final String tn = q[1];
        org.key_project.prover.sequent.Semisequent ss = left ? g.sequent().antecedent() : g.sequent().succedent();
        boolean done = false;
        for (org.key_project.prover.sequent.SequentFormula f : ss.asList()) {
          String fl = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), env.getServices()).replaceAll("\\s+", " ");
          if (!pat.matcher(fl).find()) continue;
          org.key_project.prover.sequent.PosInOccurrence pio = new org.key_project.prover.sequent.PosInOccurrence(f, org.key_project.logic.PosInTerm.getTopLevel(), left);
          de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
          org.key_project.util.collection.ImmutableList<de.uka.ilkd.key.rule.TacletApp> apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet t) { return t.name().toString().equals(tn); } }, pio, sv);
          if (apps.isEmpty()) { for (de.uka.ilkd.key.rule.TacletApp a2 : g.ruleAppIndex().getTacletAppAt(org.key_project.prover.proof.rulefilter.TacletFilter.TRUE, pio, sv)) System.out.println("AVAIL " + a2.taclet().name()); continue; }
          de.uka.ilkd.key.rule.TacletApp app = apps.head();
          de.uka.ilkd.key.nparser.KeyIO io = new de.uka.ilkd.key.nparser.KeyIO(sv, g.getLocalNamespaces());
          if (hv.length > 1) for (String kv : hv[1].split(" ;; ")) { int e = kv.indexOf('='); String svn = kv.substring(0, e).trim(); de.uka.ilkd.key.logic.JTerm t = io.parseExpression(kv.substring(e + 1).trim());
            org.key_project.logic.op.sv.SchemaVariable s0 = null; for (org.key_project.logic.op.sv.SchemaVariable x : app.uninstantiatedVars()) if (x.name().toString().equals(svn)) s0 = x;
            if (s0 == null) throw new RuntimeException("no sv " + svn + " in " + app.uninstantiatedVars());
            app = app.addCheckedInstantiation(s0, t, sv, true); }
          app = app.tryToInstantiate(sv);
          if (app == null) throw new RuntimeException("cannot instantiate");
          g.apply(app); done = true; break;
        }
        System.out.println(done ? "APPLIED" : "NOT APPLIED"); list(p, width); continue;
      }
      if (line.equals("LIST")) { list(p, width); continue; }
      if (line.startsWith("SHOW ")) { Goal g = find(p, Integer.parseInt(line.substring(5).trim())); System.out.println(g == null ? "NOGOAL" : pr(g)); System.out.println("END"); System.out.flush(); continue; }
      if (line.startsWith("SEL ")) { sel = find(p, Integer.parseInt(line.substring(4).trim())); if (sel == null) selBad = true; continue; }
      if (line.startsWith("PATH ")) { Goal g = find(p, Integer.parseInt(line.substring(5).trim())); Node x = g.node(); StringBuilder sb = new StringBuilder();
        while (x.parent() != null) { Node par = x.parent(); if (par.childrenCount() > 1) { String lab = x.getNodeInfo().getBranchLabel(); sb.insert(0, " / [" + x.serialNr() + "] " + lab); } x = par; }
        System.out.println("PATH" + sb); System.out.println("END"); System.out.flush(); continue; }
      if (line.startsWith("PRUNEPARENT ")) { int id = Integer.parseInt(line.substring(12).trim()); Deque<Node> st = new ArrayDeque<>(); st.push(p.root()); Node f = null; while (!st.isEmpty()) { Node x = st.pop(); if (x.serialNr() == id) { f = x; break; } for (int i = 0; i < x.childrenCount(); i++) st.push(x.child(i)); } if (f != null && f.parent() != null) { System.out.println("PARENT " + f.parent().serialNr()); p.pruneProof(f.parent()); restoreTaclets(p); } list(p, width); continue; }
      if (line.startsWith("STEPS ")) { String[] q = line.substring(6).trim().split(" "); int n = Integer.parseInt(q[1]); Goal g = find(p, Integer.parseInt(q[0]));
        java.util.ArrayDeque<Goal> todo = new java.util.ArrayDeque<>(); todo.add(g); int k = 0;
        while (!todo.isEmpty() && k < n) { Goal x = todo.poll(); if (x.node().isClosed()) continue;
          var app = x.getRuleAppManager().next(); if (app == null) continue; k++;
          { String rn = app.rule().name().toString(); if (removedTaclets.containsKey(rn) && x.ruleAppIndex().tacletIndex().lookup(rn) == null) { blockedCount++; if (blockedCount <= 3) { String dd = app.posInOccurrence() == null ? "" : de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) app.posInOccurrence().subTerm(), env.getServices()).replaceAll("\\s+"," "); System.out.println("BLOCKED " + rn + " @" + x.node().serialNr() + " " + dd.substring(0, Math.min(200, dd.length()))); } todo.addFirst(x); continue; } }
          String desc = app.rule().name() + " @" + x.node().serialNr() + " " + (app.posInOccurrence() == null ? "" : de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) app.posInOccurrence().subTerm(), env.getServices()).replaceAll("\\s+"," "));
          if (app.rule().name().toString().equals("div_axiom") && app.posInOccurrence() != null) {
            String ft = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) app.posInOccurrence().subTerm(), env.getServices()).replaceAll("\\s+"," ").trim();
            boolean dup = false; for (var sf : x.sequent().antecedent().asList()) { String fs = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) sf.formula(), env.getServices()).replaceAll("\\s+"," ").trim(); if (fs.replace(" ","").contains(ft.replace(" ","") + "=quotient_")) { dup = true; break; } }
            if (dup) { System.out.println("STUCK " + x.node().serialNr() + " " + ft); k--; continue; }
          }
          try { var res = x.apply(app); for (Goal y : res) todo.add(y); } catch (Throwable e) { System.out.println("CRASH k=" + k + " " + desc.substring(0, Math.min(600, desc.length()))); System.out.println("CRASHFORMULA " + (app.posInOccurrence()==null? "" : de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) app.posInOccurrence().sequentFormula().formula(), env.getServices()).replaceAll("\\s+"," ").substring(0,300)) + " inAntec=" + (app.posInOccurrence()==null?"":app.posInOccurrence().isInAntec())); break; }
        }
        System.out.println("STEPS done " + k + " blocked " + blockedCount); blockedCount = 0; list(p, width); continue; }
      if (line.startsWith("PRUNE ")) { int id = Integer.parseInt(line.substring(6).trim()); Node n = p.root(); Deque<Node> st = new ArrayDeque<>(); st.push(p.root()); Node f = null; while (!st.isEmpty()) { Node x = st.pop(); if (x.serialNr() == id) { f = x; break; } for (int i = 0; i < x.childrenCount(); i++) st.push(x.child(i)); } if (f != null) { p.pruneProof(f); restoreTaclets(p); } list(p, width); continue; }
      if (line.equals("GO")) {
        String sc = cur.toString(); cur.setLength(0);
        if (selBad) { selBad = false; System.out.println("SCRIPT ERR selected goal is not open"); list(p, width); continue; }
        Path tmp = Files.createTempFile("repl", ".kps"); Files.writeString(tmp, sc);
        try {
          de.uka.ilkd.key.scripts.ProofScriptEngine eng = new de.uka.ilkd.key.scripts.ProofScriptEngine(p);
          if (sel != null) eng.setInitiallySelectedGoal(sel);
          eng.execute(env.getUi(), tmp);
          System.out.println("OK");
        } catch (Throwable e) { System.out.println("SCRIPT ERR " + String.valueOf(e.getMessage()).split("\n")[0]); Throwable t = e; while (t.getCause()!=null && t.getCause()!=t) { t=t.getCause(); System.out.println("CAUSE " + String.valueOf(t.getMessage()).split("\n")[0]); } }
        sel = null;
        list(p, width);
        continue;
      }
      cur.append(line).append("\n");
      } catch (Throwable e) { System.out.println("ERR " + e); System.out.println("END"); System.out.flush(); }
    }
    System.exit(0);
  }
}
