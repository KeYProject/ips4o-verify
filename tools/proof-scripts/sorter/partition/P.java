import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.speclang.Contract;
import org.key_project.key.cli.prove.HeadlessProver;
import java.nio.file.*;
import java.io.*;
import java.util.*;

public class P {
  static Proof p; static KeYEnvironment<DefaultUserInterfaceControl> env; static PrintWriter tr;
  static String label(Node n) {
    List<String> l = new ArrayList<>();
    for (Node x = n; x != null; x = x.parent()) { String b = x.getNodeInfo().getBranchLabel(); if (b != null && !b.matches("\\d+ rules?")) l.add(b); }
    Collections.reverse(l); return String.join(" / ", l);
  }
  static Goal findL(String l) { if (l.startsWith("=")) { for (Goal g : p.openGoals()) if (label(g.node()).equals(l.substring(1))) return g; return null; } Goal best = null; for (Goal g : p.openGoals()) { String x = label(g.node()); if (x.endsWith(l)) return g; if (best == null && x.contains(l)) best = g; } return best; }
  static List<Goal> lastNew = new ArrayList<>();
  static Set<Integer> snap() { Set<Integer> r = new HashSet<>(); for (Goal g : p.openGoals()) r.add(g.node().serialNr()); return r; }
  static void updNew(Set<Integer> before) { lastNew = new ArrayList<>(); for (Goal g : p.openGoals()) if (!before.contains(g.node().serialNr())) lastNew.add(g); lastNew.sort((x, y) -> Integer.compare(x.node().serialNr(), y.node().serialNr())); }
  static Map<String, Goal> names = new HashMap<>();
  static Goal findRef(String r) { if (r.startsWith("$")) { Goal g = names.get(r.substring(1)); return g != null && p.openGoals().contains(g) ? g : null; }
    if (r.startsWith("L:")) return findL(r.substring(2).replace("_SP_", " ")); if (r.startsWith("@")) { int i = r.length() > 1 ? Integer.parseInt(r.substring(1)) : 0; return i < lastNew.size() ? lastNew.get(i) : null; } if (r.startsWith("#")) { List<Goal> l = new ArrayList<>(); for (Goal g : p.openGoals()) l.add(g); l.sort((x, y) -> Integer.compare(x.node().serialNr(), y.node().serialNr())); int i = Integer.parseInt(r.substring(1)); if (i < 0) i += l.size(); return i >= 0 && i < l.size() ? l.get(i) : null; } return find(Integer.parseInt(r)); }
  static Goal find(int s) { for (Goal g : p.openGoals()) if (s == 0 || g.node().serialNr() == s) return g; return null; }
  static void list() {
    System.out.println("OPEN " + p.openGoals().size());
    for (Goal g : p.openGoals()) System.out.println("G " + g.node().serialNr() + " [" + g.sequent().antecedent().size() + "|" + g.sequent().succedent().size() + "] " + label(g.node()));
  }

  static String flat(org.key_project.prover.sequent.SequentFormula f) {
    return de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), env.getServices()).replaceAll("\\s+", " ");
  }
  // mode: true = hide matching, false = keep matching (hide others)
  static int hideMatching(Goal g, java.util.regex.Pattern pat, boolean hideMatch) {
    int n = 0;
    for (boolean left : new boolean[]{true, false}) {
      while (true) {
        org.key_project.prover.sequent.Semisequent ss = left ? g.sequent().antecedent() : g.sequent().succedent();
        org.key_project.prover.sequent.SequentFormula target = null;
        for (org.key_project.prover.sequent.SequentFormula f : ss.asList()) {
          boolean m = pat.matcher(flat(f)).find();
          if (m == hideMatch) { target = f; break; }
        }
        if (target == null) break;
        de.uka.ilkd.key.rule.Taclet t = p.getEnv().getInitConfigForEnvironment().lookupActiveTaclet(new org.key_project.logic.Name(left ? "hide_left" : "hide_right"));
        org.key_project.prover.sequent.PosInOccurrence pio = new org.key_project.prover.sequent.PosInOccurrence(target, org.key_project.logic.PosInTerm.getTopLevel(), left);
        de.uka.ilkd.key.rule.TacletApp app = de.uka.ilkd.key.rule.PosTacletApp.createPosTacletApp((de.uka.ilkd.key.rule.FindTaclet) t, de.uka.ilkd.key.rule.inst.SVInstantiations.EMPTY_SVINSTANTIATIONS, pio, p.getServices());
        org.key_project.logic.op.sv.SchemaVariable sv = t.collectSchemaVars().iterator().next();
        app = app.addCheckedInstantiation(sv, (de.uka.ilkd.key.logic.JTerm) target.formula(), p.getServices(), true);
        g = g.apply(app).head();
        n++;
      }
    }
    return n;
  }
  public static void main(String[] a) throws Exception {
    env = KeYEnvironment.load(Paths.get(a[0]));
    Contract c = null;
    for (Contract k : env.getServices().getSpecificationRepository().getAllContracts()) if (k.getName().equals(a[1])) c = k;
    if (c == null) { System.out.println("NO CONTRACT"); System.exit(3); }
    p = HeadlessProver.createProof(env, c);
    tr = new PrintWriter(new FileWriter(a[2], true), true);
    System.out.println("READY\nEND"); System.out.flush();
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
    String line; StringBuilder cur = null; int target = 0; String tlabel = null; String tref = "0";
    while ((line = in.readLine()) != null) {
      try {
      if (cur != null) {
        if (!line.equals("GO")) { cur.append(line).append("\n"); continue; }
        Goal g = tlabel != null ? findL(tlabel) : findRef(tref);
        if (g == null) { System.out.println("NO GOAL " + target + " " + tlabel); }
        else {
          Path tmp = Files.createTempFile(Paths.get(System.getProperty("java.io.tmpdir")), "r", ".kps"); Files.writeString(tmp, cur.toString());
          Set<Integer> bef = snap(); ProofScriptEngineWrap.run(p, env, g, tmp); updNew(bef);
          tr.println((tlabel != null ? "@label " + tlabel : "@goal " + tref) + "\n" + cur.toString().trim() + "\n@end");
        }
        cur = null; list(); System.out.println("END"); System.out.flush(); continue;
      }
      if (line.equals("QUIT")) break;
      if (line.startsWith("RUNL ")) { tlabel = line.substring(5).trim(); cur = new StringBuilder(); continue; }
      if (line.startsWith("RUN")) { tlabel = null; tref = line.substring(3).trim(); cur = new StringBuilder(); continue; }
      if (line.startsWith("NAME ")) { String[] q = line.split(" "); Goal g = findRef(q[2]); names.put(q[1], g); System.out.println(g == null ? "NO GOAL" : "NAMED " + g.node().serialNr()); tr.println(line); }
      else if (line.startsWith("AUTOSUB ")) { String[] q = line.split(" ", 3); Goal g0 = findRef(q[1]);
          if (g0 == null) System.out.println("NO GOAL");
          else { Node root = g0.node(); Path tmp = Files.createTempFile(Paths.get(System.getProperty("java.io.tmpdir")), "r", ".kps"); String autoArgs = q[2]; int maxit = 500; java.util.regex.Matcher mm = java.util.regex.Pattern.compile("\\s*maxit=(\\d+)").matcher(autoArgs); if (mm.find()) { maxit = Integer.parseInt(mm.group(1)); autoArgs = mm.replaceAll(""); }
            Files.writeString(tmp, "auto " + autoArgs + ";\n");
            Set<Integer> stuck = new HashSet<>(); int iters = 0;
            while (iters++ < maxit) { Goal t = null;
              for (Goal g : p.openGoals()) { if (stuck.contains(g.node().serialNr())) continue; for (Node x = g.node(); x != null; x = x.parent()) if (x == root) { t = g; break; } if (t != null) break; }
              if (t == null) break; int sn = t.node().serialNr(); Set<Integer> bef = snap();
              ProofScriptEngineWrap.run(p, env, t, tmp);
              if (snap().contains(sn)) stuck.add(sn); }
            int left = 0; for (Goal g : p.openGoals()) for (Node x = g.node(); x != null; x = x.parent()) if (x == root) { left++; break; }
            System.out.println("AUTOSUB LEFT " + left); tr.println(line); }
          list(); }
      else if (line.startsWith("TOPRULE ")) { String[] q = line.split(" ", 5); Goal g = findRef(q[1]);
          if (g == null) System.out.println("NO GOAL");
          else { boolean left = q[3].equals("L"); java.util.regex.Pattern pat = java.util.regex.Pattern.compile(q[4]);
            org.key_project.prover.sequent.Semisequent ss = left ? g.sequent().antecedent() : g.sequent().succedent();
            boolean done = false;
            for (org.key_project.prover.sequent.SequentFormula f : ss.asList()) {
              if (!pat.matcher(flat(f)).find()) continue;
              org.key_project.prover.sequent.PosInOccurrence pio = new org.key_project.prover.sequent.PosInOccurrence(f, org.key_project.logic.PosInTerm.getTopLevel(), left);
              for (de.uka.ilkd.key.rule.TacletApp app : g.ruleAppIndex().getTacletAppAt(org.key_project.prover.proof.rulefilter.TacletFilter.TRUE, pio, p.getServices())) {
                if (!app.taclet().name().toString().equals(q[2])) continue;
                de.uka.ilkd.key.rule.TacletApp a2 = app.tryToInstantiate(p.getServices());
                if (a2 == null) continue;
                Set<Integer> bef = snap(); g.apply(a2); updNew(bef); done = true; break; }
              if (done) break; }
            System.out.println(done ? "APPLIED" : "NOT APPLIED"); if (done) tr.println(line); }
          list(); }
      else if (line.startsWith("RULEIN ")) { String[] q = line.split(" ", 6); Goal g = findRef(q[1]);
          if (g == null) System.out.println("NO GOAL");
          else { boolean left = q[3].equals("L"); java.util.regex.Pattern pat = java.util.regex.Pattern.compile(q[4]); java.util.regex.Pattern sp = java.util.regex.Pattern.compile(q[5]);
            org.key_project.prover.sequent.Semisequent ss = left ? g.sequent().antecedent() : g.sequent().succedent();
            de.uka.ilkd.key.rule.TacletApp found = null;
            for (org.key_project.prover.sequent.SequentFormula f : ss.asList()) {
              if (!pat.matcher(flat(f)).find()) continue;
              java.util.ArrayDeque<org.key_project.prover.sequent.PosInOccurrence> todo = new java.util.ArrayDeque<>();
              todo.add(new org.key_project.prover.sequent.PosInOccurrence(f, org.key_project.logic.PosInTerm.getTopLevel(), left));
              while (!todo.isEmpty() && found == null) { org.key_project.prover.sequent.PosInOccurrence pio = todo.poll();
                String st = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) pio.subTerm(), env.getServices()).replaceAll("\\s+", " ");
                if (sp.matcher(st).matches()) {
                  for (de.uka.ilkd.key.rule.TacletApp app : g.ruleAppIndex().getTacletAppAt(org.key_project.prover.proof.rulefilter.TacletFilter.TRUE, pio, p.getServices())) {
                    if (!app.taclet().name().toString().equals(q[2])) continue;
                    java.util.List<de.uka.ilkd.key.rule.TacletApp> cands = new java.util.ArrayList<>();
                    if (app.assumesInstantionsComplete()) cands.add(app); else for (de.uka.ilkd.key.rule.TacletApp x : app.findIfFormulaInstantiations(g.sequent(), p.getServices())) cands.add(x);
                    for (de.uka.ilkd.key.rule.TacletApp c2 : cands) { de.uka.ilkd.key.rule.TacletApp a2 = c2.tryToInstantiate(p.getServices());
                      if (a2 != null) { found = a2; break; } }
                    if (found != null) break; } }
                for (int i = 0; i < pio.subTerm().arity(); i++) todo.add(pio.down(i)); }
              if (found != null) break; }
            if (found != null) { Set<Integer> bef = snap(); g.apply(found); updNew(bef); tr.println(line); }
            System.out.println(found != null ? "APPLIED" : "NOT APPLIED"); }
          list(); }
      else if (line.equals("LIST")) { list(); }
      else if (line.startsWith("SHOW ")) { Goal g = find(Integer.parseInt(line.substring(5).trim())); System.out.println(g == null ? "NO GOAL" : de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices())); }
      else if (line.startsWith("HIDE ") || line.startsWith("KEEP ") || line.startsWith("HIDEL ") || line.startsWith("KEEPL ")) {
          String[] parts = line.split(" ", 3); boolean byLabel = parts[0].endsWith("L");
          Goal g = byLabel ? findL(parts[1].replace("_SP_", " ")) : findRef(parts[1]);
          if (g == null) System.out.println("NO GOAL");
          else { Set<Integer> bef = snap(); int n = hideMatching(g, java.util.regex.Pattern.compile(parts[2]), parts[0].startsWith("HIDE")); updNew(bef); System.out.println("HIDDEN " + n); tr.println(line); }
          list(); }
      else if (line.startsWith("SAVE ")) { ProofSaver.saveToFile(Paths.get(line.substring(5).trim()), p); System.out.println("SAVED OPEN=" + p.openGoals().size()); }
      else if (line.startsWith("PRUNE ")) { int s = Integer.parseInt(line.substring(6).trim()); Node n = null;
          for (Iterator<Node> it = p.root().subtreeIterator(); it.hasNext();) { Node x = it.next(); if (x.serialNr() == s) n = x; }
          if (n != null) { p.pruneProof(n); tr.println("@prune " + s); } list(); }
      else System.out.println("UNKNOWN " + line);
      } catch (Throwable e) { System.out.println("ERR " + e); Throwable t = e; while (t.getCause() != null && t.getCause() != t) { t = t.getCause(); System.out.println("CAUSE " + String.valueOf(t.getMessage()).split("\n")[0]); } cur = null; }
      System.out.println("END"); System.out.flush();
    }
    System.exit(0);
  }
}
class ProofScriptEngineWrap {
  static void run(Proof p, KeYEnvironment<DefaultUserInterfaceControl> env, Goal g, Path f) throws Exception {
    de.uka.ilkd.key.scripts.ProofScriptEngine eng = new de.uka.ilkd.key.scripts.ProofScriptEngine(p);
    eng.setInitiallySelectedGoal(g);
    try { eng.execute(env.getUi(), f); System.out.println("OK"); }
    catch (Throwable e) { System.out.println("SCRIPT ERR " + String.valueOf(e.getMessage()).split("\n")[0]); Throwable t = e; while (t.getCause()!=null && t.getCause()!=t) { t=t.getCause(); System.out.println("CAUSE " + String.valueOf(t.getMessage()).split("\n")[0]); } }
  }
}
