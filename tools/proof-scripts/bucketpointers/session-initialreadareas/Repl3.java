import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.speclang.Contract;
import org.key_project.key.cli.prove.HeadlessProver;
import java.nio.file.*;
import java.io.*;
import java.util.*;

public class Repl3 {
  static KeYEnvironment<DefaultUserInterfaceControl> env;
  static String pr(Goal g) { return de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices()); }
  static String succ(Goal g, int w) { String s = pr(g); int i = s.lastIndexOf("==>"); s = (i >= 0 ? s.substring(i) : s).replaceAll("\\s+", " "); return s.length() > w ? s.substring(0, w) : s; }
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

      if (line.startsWith("DEPAT ")) {
        // DEPAT goal L|R formulaRegex ||| subtermRegex : Use Dependency Contract on matched observer term (heap arg replaced by base heap as step)
        String[] hv = line.substring(6).split(" \\|\\|\\| ", 2);
        String[] q = hv[0].split(" ", 3);
        Goal g = find(p, Integer.parseInt(q[0])); boolean left = q[1].equals("L"); java.util.regex.Pattern pat = java.util.regex.Pattern.compile(q[2]);
        java.util.regex.Pattern sp = java.util.regex.Pattern.compile(hv[1].trim());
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
            de.uka.ilkd.key.logic.JTerm[] subs = t.subs().toArray(new de.uka.ilkd.key.logic.JTerm[0]);
            subs[0] = sv.getTermFactory().createTerm(sv.getTypeConverter().getHeapLDT().getHeap());
            de.uka.ilkd.key.logic.JTerm stepT = sv.getTermFactory().createTerm(t.op(), subs, t.boundVars(), t.getLabels());
            org.key_project.prover.sequent.PosInOccurrence stepPio = null;
            for (boolean lft : new boolean[]{true,false}) {
              for (org.key_project.prover.sequent.SequentFormula f2 : (lft ? g.sequent().antecedent() : g.sequent().succedent()).asList()) {
                Deque<org.key_project.logic.PosInTerm> st2 = new ArrayDeque<>(); st2.push(org.key_project.logic.PosInTerm.getTopLevel());
                while (!st2.isEmpty() && stepPio == null) { org.key_project.logic.PosInTerm p2 = st2.pop(); org.key_project.logic.Term t2 = p2.getSubTerm(f2.formula()); if (t2.equals(stepT) || (t2.op()==stepT.op() && t2.toString().replaceAll("<<[^<>]*>>","").equals(stepT.toString().replaceAll("<<[^<>]*>>","")))) { stepPio = new org.key_project.prover.sequent.PosInOccurrence(f2, p2, lft); break; } for (int i = t2.arity() - 1; i >= 0; i--) st2.push(p2.down(i)); }
                if (stepPio != null) break;
              }
              if (stepPio != null) break;
            }
            if (stepPio == null) { System.out.println("DBG no step term for " + de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(stepT, env.getServices()).replaceAll("\\s+"," ") + " op=" + t.op() + " sub0=" + t.sub(0) + " cls=" + t.sub(0).op().getClass()); continue; }
            for (Object ra : g.ruleAppIndex().getBuiltInRules(g, pio)) {
              if (!(ra instanceof de.uka.ilkd.key.rule.UseDependencyContractApp)) continue;
              de.uka.ilkd.key.rule.UseDependencyContractApp app = ((de.uka.ilkd.key.rule.UseDependencyContractApp) ra).setStep(stepPio);
              app = app.tryToInstantiateContract(sv);
              if (app == null) { System.out.println("DBG no contract"); continue; }
              g.apply(app); done = true; break outer2;
            }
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
      if (line.startsWith("SEL ")) { sel = find(p, Integer.parseInt(line.substring(4).trim())); continue; }
      if (line.startsWith("PRUNE ")) { int id = Integer.parseInt(line.substring(6).trim()); Node n = p.root(); Deque<Node> st = new ArrayDeque<>(); st.push(p.root()); Node f = null; while (!st.isEmpty()) { Node x = st.pop(); if (x.serialNr() == id) { f = x; break; } for (int i = 0; i < x.childrenCount(); i++) st.push(x.child(i)); } if (f != null) p.pruneProof(f); list(p, width); continue; }
      if (line.equals("GO")) {
        String sc = cur.toString(); cur.setLength(0);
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
