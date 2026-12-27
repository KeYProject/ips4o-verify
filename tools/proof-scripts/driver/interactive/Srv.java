import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.logic.JTerm;
import de.uka.ilkd.key.rule.TacletApp;
import org.key_project.logic.PosInTerm;
import org.key_project.prover.sequent.*;
import org.key_project.util.collection.ImmutableList;
import java.nio.file.*;
import java.io.*;
import java.util.*;
import java.util.regex.*;

public class Srv {
  static Proof p; static KeYEnvironment<DefaultUserInterfaceControl> env;
  static List<Goal> sel() { List<Goal> r = new ArrayList<>(); for (Goal g : p.openGoals()) if (DrvS.under(g, DrvS.selset())) r.add(g); return r; }
  static String pr(JTerm t) { return DrvS.pr(p, t); }
  static Goal byId(int i) { for (Goal g : p.openGoals()) if (g.node().serialNr() == i) return g; return null; }
  static Node node(int id) { ArrayDeque<Node> st = new ArrayDeque<>(); st.push(p.root()); while (!st.isEmpty()) { Node x = st.pop(); if (x.serialNr() == id) return x; for (int c = 0; c < x.childrenCount(); c++) st.push(x.child(c)); } return null; }
  static String cut(String s, int w) { return s.length() > w ? s.substring(0, w) + "...(" + s.length() + ")" : s; }
  static final Pattern TRIV = Pattern.compile("^\\S+ = (null|TRUE|values|bucket_starts|storage\\.\\w+|result_from_sorted_samples\\.\\w+)$|^\\S+\\.\\$created(@\\S+)? = TRUE$");
  static void ls(int w) { List<Goal> gs = sel(); int cnt = 0; Map<String,Integer> occ = new HashMap<>(); if (gs.size() > 2) for (Goal g : gs) for (var f : g.sequent().succedent().asList()) occ.merge(pr((JTerm) f.formula()), 1, Integer::sum); System.out.println("OPEN " + p.openGoals().size() + " sel " + gs.size());
    for (Goal g : gs) { if (++cnt > 14) break; StringBuilder sb = new StringBuilder(); int triv = 0; for (var f : g.sequent().succedent().asList()) { String s = pr((JTerm) f.formula()); if (TRIV.matcher(s).find()) { triv++; continue; } if (gs.size() > 2 && occ.get(s) * 2 > gs.size()) { continue; } sb.append(" ;; ").append(cut(s, w)); }
      System.out.println("  G" + g.node().serialNr() + " [" + g.sequent().antecedent().size() + "/" + g.sequent().succedent().size() + " t" + triv + "]" + sb); } }
  static void show(Goal g, String re, int w) { Pattern pt = Pattern.compile(re); boolean ante = true; int k = 0;
    for (var side : List.of(g.sequent().antecedent(), g.sequent().succedent())) { for (var f : side.asList()) { k++; String s = pr((JTerm) f.formula()); if (pt.matcher(s).find()) System.out.println((ante ? "L" : "R") + k + " " + cut(s, w)); } ante = false; } }
  static int prop(Goal g0, Set<String> names) { ArrayDeque<Goal> td = new ArrayDeque<>(); td.add(g0); int n = 0;
    outer: while (!td.isEmpty() && n < 2000) { Goal g = td.poll();
      for (boolean ante : new boolean[]{true, false}) for (var sf : (ante ? g.sequent().antecedent() : g.sequent().succedent()).asList()) {
        String o = ((JTerm) sf.formula()).op().name().toString();
        String rn = switch (o) { case "and" -> ante ? "andLeft" : "andRight"; case "or" -> ante ? "orLeft" : "orRight"; case "imp" -> ante ? "impLeft" : "impRight"; case "not" -> ante ? "notLeft" : "notRight"; case "all" -> ante ? null : "allRight"; case "exists" -> ante ? "exLeft" : null; default -> null; };
        if (rn == null && ((JTerm) sf.formula()).op() == de.uka.ilkd.key.logic.op.Quantifier.ALL && !ante) rn = "allRight";
        if (rn == null && ((JTerm) sf.formula()).op() == de.uka.ilkd.key.logic.op.Quantifier.EX && ante) rn = "exLeft";
        if (rn == null || !names.contains(rn)) continue;
        var ap = DrvS.findAt(g, p, rn, new PosInOccurrence(sf, PosInTerm.getTopLevel(), ante)); if (ap == null) continue;
        for (Goal c : g.apply(ap)) td.add(c); n++; continue outer; } }
    return n; }
  // all <taclet> <subregex>: apply taclet at every matching subterm (repeat until none, max)
  static void all(String tn, String re, int max, String side) { Pattern pt = Pattern.compile(re); int tot = 0;
    for (Goal g0 : sel()) { Goal g = g0; int n = 0; Set<String> done = new HashSet<>();
      loop: while (n < max) {
        for (boolean ante : new boolean[]{true, false}) { if (side.equals("L") && !ante || side.equals("R") && ante) continue;
          for (var sf : (ante ? g.sequent().antecedent() : g.sequent().succedent()).asList()) {
          ArrayDeque<PosInTerm> q = new ArrayDeque<>(); q.add(PosInTerm.getTopLevel());
          while (!q.isEmpty()) { var pos = q.poll(); JTerm t = (JTerm) pos.getSubTerm(sf.formula()); if (t.op() instanceof de.uka.ilkd.key.logic.op.UpdateApplication) continue; for (int i = 0; i < t.arity(); i++) q.add(pos.down(i));
            String s = pr(t); if (!pt.matcher(s).matches()) continue;
            String key = ante + "|" + sf.formula().hashCode() + "|" + pos; if (done.contains(key)) continue; done.add(key);
            TacletApp ap; try { ap = DrvS.findAt(g, p, tn, new PosInOccurrence(sf, pos, ante)); } catch (Throwable e) { continue; }
            if (ap == null) continue;
            var res = g.apply(ap); n++; tot++; if (res.isEmpty()) break loop; g = res.head(); continue loop; } } }
        break; } }
    System.out.println("ALL " + tn + " " + tot); }
  static void hide(boolean ante, Pattern pt) { int n = 0; for (Goal g0 : sel()) { Goal g = g0; boolean ch = true; while (ch) { ch = false; for (var sf : (ante ? g.sequent().antecedent() : g.sequent().succedent()).asList()) if (pt.matcher(pr((JTerm) sf.formula())).find()) { var ap = DrvS.findAt(g, p, ante ? "hide_left" : "hide_right", new PosInOccurrence(sf, PosInTerm.getTopLevel(), ante)); if (ap == null) continue; g = g.apply(ap).head(); n++; ch = true; break; } } } System.out.println("HID " + n); }
  static void inst(String tn, boolean ante, String re, String svn, String term) { Pattern pt = Pattern.compile(re);
    for (Goal g : sel()) { boolean ok = false; for (var sf : (ante ? g.sequent().antecedent() : g.sequent().succedent()).asList()) { if (!pt.matcher(pr((JTerm) sf.formula())).find()) continue;
        var sv = p.getServices().getOverlay(g.getLocalNamespaces());
        var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, new PosInOccurrence(sf, PosInTerm.getTopLevel(), ante), sv);
        if (apps.isEmpty()) continue; var ap = apps.head(); org.key_project.logic.op.sv.SchemaVariable x = null; for (var y : ap.uninstantiatedVars()) if (y.name().toString().equals(svn)) x = y;
        if (x == null) { System.out.println("no sv in " + ap.uninstantiatedVars()); continue; }
        g.apply(ap.addCheckedInstantiation(x, DrvS.parseIn(p, g, term), sv, true).tryToInstantiate(sv)); ok = true; break; }
      System.out.println("INST " + g.node().serialNr() + " " + ok); } }
  static void cmd(String l) throws Exception {
    if (l.isBlank() || l.startsWith("#")) return;
    if (l.startsWith("@")) { DrvS.SELOV = l.substring(1).trim(); DrvS.MATCH = ""; return; }
    if (l.startsWith("~")) { DrvS.MATCH = l.substring(1); return; }
    if (l.startsWith("?")) { ls(l.length() > 1 ? Integer.parseInt(l.substring(1).trim()) : 300); return; }
    if (l.startsWith(".")) { DrvS.op(p, env, l.substring(1)); return; }
    String[] q = l.split(" ", 2); String a = q.length > 1 ? q[1] : "";
    switch (q[0]) {
      case "show": { String[] z = a.split(" ", 3); Goal g = byId(Integer.parseInt(z[0])); if (g == null) { System.out.println("NOGOAL"); break; } show(g, z.length > 2 ? z[2] : ".", z.length > 1 ? Integer.parseInt(z[1]) : 400); break; }
      case "node": { String[] z = a.split(" "); Node n = node(Integer.parseInt(z[0])); int w = z.length > 1 ? Integer.parseInt(z[1]) : 400; int k = 0; for (var f : n.sequent().antecedent().asList()) System.out.println("L" + (++k) + " " + cut(pr((JTerm) f.formula()), w)); for (var f : n.sequent().succedent().asList()) System.out.println("R" + (++k) + " " + cut(pr((JTerm) f.formula()), w)); break; }
      case "path": { Node n = node(Integer.parseInt(a.split(" ")[0])); int m = a.contains(" ") ? Integer.parseInt(a.split(" ")[1]) : 10; for (int i = 0; i < m && n.parent() != null; i++) { Node pa = n.parent(); System.out.println("  " + pa.serialNr() + " " + pa.getAppliedRuleApp().rule().name() + (pa.childrenCount() > 1 ? "  [" + pa.childrenCount() + "] -> " + n.getNodeInfo().getBranchLabel() : "") + (pa.getAppliedRuleApp().posInOccurrence() == null ? "" : " @ " + cut(pr((JTerm) pa.getAppliedRuleApp().posInOccurrence().subTerm()), 100))); n = pa; } break; }
      case "splits": { Node n = node(Integer.parseInt(a)); while (n.parent() != null) { Node pa = n.parent(); if (pa.childrenCount() > 1) System.out.println("  " + n.serialNr() + " " + cut(n.getNodeInfo().getBranchLabel() == null ? "-" : n.getNodeInfo().getBranchLabel(), 120)); n = pa; } break; }
      case "prune": for (String x : a.split(",")) { Node n = node(Integer.parseInt(x.trim())); if (n == null) System.out.println("no node"); else { p.pruneProof(n); System.out.println("pruned, open " + p.openGoals().size()); } } break;
      case "save": ProofSaver.saveToFile(Paths.get(a), p); System.out.println("saved open " + p.openGoals().size()); break;
      case "hide": hide(a.startsWith("L"), Pattern.compile(a.substring(2))); break;
      case "prop": { Set<String> ns = new HashSet<>(Arrays.asList((a.isBlank() ? "andLeft+andRight+orRight+impRight+notLeft+notRight+allRight+exLeft" : a).split("\\+"))); int n = 0; for (Goal g : sel()) n += prop(g, ns); System.out.println("PROP " + n); break; }
      case "all": { String[] z = a.split(" ", 2); all(z[0], z.length > 1 ? z[1] : ".*", 200, ""); break; }
      case "allL": { String[] z = a.split(" ", 2); all(z[0], z.length > 1 ? z[1] : ".*", 200, "L"); break; }
      case "allR": { String[] z = a.split(" ", 2); all(z[0], z.length > 1 ? z[1] : ".*", 200, "R"); break; }
      case "one": { String[] z = a.split(" ", 2); all(z[0], z.length > 1 ? z[1] : ".*", 1, ""); break; }
      case "exr": { String[] z = a.split("@@"); inst(z.length > 2 ? z[2] : "exRight", false, z[0], "t", z[1]); break; }
      case "alll": { String[] z = a.split("@@"); inst("allLeft", true, z[0], "t", z[1]); break; }
      case "tac": { int c = 0; for (var t : p.getInitConfig().activatedTaclets()) if (Pattern.compile(a).matcher(t.name().toString()).find()) { System.out.println(c < 6 ? t.toString() : t.name().toString()); c++; } break; }
      case "kps": { Path tmp = Files.createTempFile("srv", ".kps"); Files.writeString(tmp, a); for (Goal g : sel()) try { var e = new de.uka.ilkd.key.scripts.ProofScriptEngine(p); e.setInitiallySelectedGoal(g); e.execute(env.getUi(), tmp); System.out.println("KPS ok"); } catch (Throwable t) { Throwable c = t; while (c.getCause() != null) c = c.getCause(); System.out.println("KPS err " + cut(String.valueOf(t.getMessage()), 300) + " / " + cut(String.valueOf(c.getMessage()), 300)); } break; }
      default: System.out.println("?? " + l); }
  }
  public static void main(String[] a) throws Exception {
    env = KeYEnvironment.load(Paths.get(a[0])); p = env.getLoadedProof(); DrvS.ENV = env; DrvS.SELOV = ""; DrvS.MATCH = "";
    var rr = env.getReplayResult(); System.out.println("LOADED open " + p.openGoals().size() + " errs " + (rr == null ? 0 : rr.getErrorList().size()));
    System.out.println("##READY"); System.out.flush();
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in)); String line;
    while ((line = in.readLine()) != null) { if (line.equals("quit")) System.exit(0); if (line.startsWith("##")) { System.out.println(line); System.out.flush(); continue; }
      try { long t0 = System.currentTimeMillis(); cmd(line); long dt = System.currentTimeMillis() - t0; if (dt > 3000) System.out.println("  (" + dt / 1000 + "s)"); } catch (Throwable e) { System.out.println("ERR " + e); if (e instanceof NullPointerException) e.printStackTrace(System.out); } System.out.flush(); }
    System.exit(0);
  }
}
