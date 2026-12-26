import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import org.key_project.util.collection.ImmutableList;
import java.nio.file.*;
import java.util.*;

// Drv8 in.proof out.proof dumpdir   env: AUTO="serial:steps,..|all:steps"  SCRIPT=kps SEL=serials(comma)|all
public class Drv12 {
  static String txt(Goal g, KeYEnvironment<?> env) { return de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices()); }
  public static void main(String[] a) throws Exception {
    if (System.getenv("NOORIGIN") != null) { de.uka.ilkd.key.settings.ProofIndependentSettings.DEFAULT_INSTANCE.getTermLabelSettings().setUseOriginLabels(false); System.out.println("NOORIGIN set"); }
    KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(Paths.get(a[0]));
    Proof p = env.getLoadedProof();
    System.out.println("LOADED open " + p.openGoals().size());
    if (System.getenv("PRUNE") != null) { for (String sn : System.getenv("PRUNE").split(",")) { int sr = Integer.parseInt(sn.trim()); Node nd = null; java.util.ArrayDeque<Node> st = new java.util.ArrayDeque<>(); st.push(p.root()); while (!st.isEmpty()) { Node x = st.pop(); if (x.serialNr() == sr) { nd = x; break; } for (int ci = 0; ci < x.childrenCount(); ci++) st.push(x.child(ci)); } if (nd == null) { System.out.println("PRUNE notfound " + sr); continue; } p.pruneProof(nd); System.out.println("PRUNED " + sr + " open " + p.openGoals().size()); } }
    if (System.getenv("NOTACLET0") != null) for (Goal g : p.openGoals()) for (String tn : System.getenv("NOTACLET0").split(",")) { var ap = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap != null) { g.ruleAppIndex().tacletIndex().remove(ap); g.ruleAppIndex().clearIndexes(); System.out.println("NOTACLET0 " + g.node().serialNr() + " " + tn); } }
    String scr = System.getenv("SCRIPT"); String sel = System.getenv("SEL"); Map<String,String> smap = new HashMap<>(); if (System.getenv("SMAP")!=null) for (String l : Files.readAllLines(Paths.get(System.getenv("SMAP")))) { String[] q=l.trim().split("\\s+"); if (q.length==2) smap.put(q[0],q[1]); } if (scr==null && !smap.isEmpty()) scr="MAP";
    if (scr != null) {
      Set<String> ss = sel == null ? null : new HashSet<>(Arrays.asList(sel.split(",")));
      List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g);
      for (Goal g : gs) { if (!p.openGoals().contains(g)) continue;
        if (ss != null && !ss.contains("all") && !ss.contains("" + g.node().serialNr())) continue; String sc = smap.isEmpty()? scr : smap.get("" + g.node().serialNr()); if (sc == null) continue;
        try { var eng = new de.uka.ilkd.key.scripts.ProofScriptEngine(p); eng.setInitiallySelectedGoal(g); eng.execute(env.getUi(), Paths.get(sc)); }
        catch (Exception e) { Throwable c=e; while(c.getCause()!=null) c=c.getCause(); System.out.println("CAUSE " + c); System.out.println("SCRIPT ERR " + g.node().serialNr() + " " + e.toString().substring(0, Math.min(3000, e.toString().length()))); } }
      System.out.println("SCRIPT done open " + p.openGoals().size());
    }
    if (System.getenv("HIDES") != null) for (String spec : System.getenv("HIDES").split(";;")) {
      String[] q = spec.split("\\|\\|\\|"); java.util.regex.Pattern showp = java.util.regex.Pattern.compile(q[0]); boolean left = q[1].equals("L"); java.util.regex.Pattern pat = java.util.regex.Pattern.compile(q[2]);
      final String tn = left ? "hide_left" : "hide_right";
      List<Goal> gl = new ArrayList<>(); for (Goal g : p.openGoals()) gl.add(g);
      for (Goal g0 : gl) { Goal g = g0;
        boolean isShow = false; for (var f : g.sequent().succedent().asList()) { String fl = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), env.getServices()).replaceAll("\\s+", " ").trim(); if (showp.matcher(fl).find()) isShow = true; }
        if (!isShow) continue; int n = 0;
        de.uka.ilkd.key.java.Services sv = p.getServices().getOverlay(g.getLocalNamespaces());
        while (true) {
          org.key_project.prover.sequent.Semisequent ss = left ? g.sequent().antecedent() : g.sequent().succedent();
          org.key_project.prover.sequent.SequentFormula tgt = null;
          for (org.key_project.prover.sequent.SequentFormula f : ss.asList()) {
            String fl = de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) f.formula(), env.getServices()).replaceAll("\\s+", " ").trim();
            if (pat.matcher(fl).find() && !(!left && showp.matcher(fl).find())) { tgt = f; break; } }
          if (tgt == null) break;
          org.key_project.prover.sequent.PosInOccurrence pio = new org.key_project.prover.sequent.PosInOccurrence(tgt, org.key_project.logic.PosInTerm.getTopLevel(), left);
          org.key_project.util.collection.ImmutableList<de.uka.ilkd.key.rule.TacletApp> apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(tn); } }, pio, sv);
          if (apps.isEmpty()) break;
          g = g.apply(apps.head().tryToInstantiate(sv)).head(); n++;
        }
        System.out.println("HIDDEN " + g0.node().serialNr() + " " + n);
      }
    }
    if (System.getenv("PEEK") != null) for (Goal g : p.openGoals()) { try { var ra = g.getRuleAppManager().next(); System.out.println("PEEK " + g.node().serialNr() + " " + (ra == null ? "null" : ra.rule().name() + " @ " + (ra.posInOccurrence()==null?"-":de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm((de.uka.ilkd.key.logic.JTerm) ra.posInOccurrence().subTerm(), env.getServices()).replaceAll("\\s+"," ")))); } catch (Throwable t) { System.out.println("PEEK ERR " + t); } }
    if (System.getenv("DIVFIX") != null) divfix(p, env, Integer.parseInt(System.getenv("DIVFIX")));
    if (System.getenv("FIXCA") != null) fixca(p, env, System.getenv("FIXCA"));
    if (System.getenv("NOTACLET") != null) for (Goal g : p.openGoals()) for (String tn : System.getenv("NOTACLET").split(",")) { var ap = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap != null) { g.ruleAppIndex().tacletIndex().remove(ap); g.ruleAppIndex().clearIndexes(); System.out.println("NOTACLET " + g.node().serialNr() + " " + tn); } }
    if (System.getenv("PLAN") != null) for (String st : System.getenv("PLAN").split(",")) {
      char c = st.charAt(0); String arg = st.substring(1);
      if (c == 'A') { p.getSettings().getStrategySettings().setMaxSteps(Integer.parseInt(arg)); List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g); for (Goal g : gs) { if (!p.openGoals().contains(g)) continue; env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(g)); } }
      else if (c == 'D') divfix(p, env, Integer.parseInt(arg));
      else if (c == 'F') fixca(p, env, arg);
      else if (c == 'S') { String[] q = arg.split("="); de.uka.ilkd.key.strategy.StrategyProperties sp = p.getSettings().getStrategySettings().getActiveStrategyProperties(); sp.setProperty(q[0], q[1]); de.uka.ilkd.key.strategy.JavaStrategy.updateStrategySettings(p, sp); p.setActiveStrategy(p.getServices().getProfile().getDefaultStrategyFactory().create(p, sp)); }
      else if (c == 'N') { for (Goal g : p.openGoals()) for (String tn : arg.split("\\+")) { var ap = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap != null) { g.ruleAppIndex().tacletIndex().remove(ap); g.ruleAppIndex().clearIndexes(); } } }
      System.out.println("PLAN " + st + " open " + p.openGoals().size()); System.out.flush();
    }
    String au = System.getenv("AUTO");
    String[] strr = System.getenv("STRATR") == null ? new String[0] : System.getenv("STRATR").split(";", -1); int rix = 0;
    if (au != null) for (String rd : au.split(",")) {
      if (rix < strr.length && !strr[rix].isEmpty()) for (String kv : strr[rix].split(",")) { String[] q = kv.split("="); de.uka.ilkd.key.strategy.StrategyProperties sp = p.getSettings().getStrategySettings().getActiveStrategyProperties(); sp.setProperty(q[0], q[1]); de.uka.ilkd.key.strategy.JavaStrategy.updateStrategySettings(p, sp); p.setActiveStrategy(p.getServices().getProfile().getDefaultStrategyFactory().create(p, sp)); System.out.println("STRAT " + q[0] + "=" + p.getSettings().getStrategySettings().getActiveStrategyProperties().getProperty(q[0])); }
      rix++;
      p.getSettings().getStrategySettings().setMaxSteps(Integer.parseInt(rd));
      List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g);
      for (Goal g : gs) { if (!p.openGoals().contains(g)) continue;
        env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(g)); }
      System.out.println("AUTO " + rd + " open " + p.openGoals().size()); System.out.flush();
    }
    Path dd = Paths.get(a[2]); Files.createDirectories(dd);
    for (Goal g : p.openGoals()) { String t = txt(g, env); Files.writeString(dd.resolve("g" + g.node().serialNr() + ".txt"), t);
      int k = t.indexOf("==>"); String su = t.substring(k).replaceAll("\\s+"," ");
      System.out.println("  G " + g.node().serialNr() + " len=" + t.length() + " " + su.substring(0, Math.min(300, su.length())));
      if (System.getenv("LAST") != null) { Node n = g.node(); StringBuilder sb = new StringBuilder(); for (int i = 0; i < Integer.parseInt(System.getenv("LAST")) && n != null; i++) { n = n.parent(); if (n != null && n.getAppliedRuleApp() != null) sb.insert(0, n.getAppliedRuleApp().rule().name() + " "); } System.out.println("    LAST " + sb); }
      if (System.getenv("PATHS") != null) { StringBuilder sb = new StringBuilder(); Node n = g.node(); while (n != null) { String bl = n.getNodeInfo().getBranchLabel(); if (bl != null) sb.insert(0, " / [" + n.serialNr() + "] " + bl); n = n.parent(); } System.out.println("    PATH" + sb);
        String lab = System.getenv("LABEL"); if (lab != null) { Node m = g.node(); while (m != null && (m.getNodeInfo().getBranchLabel() == null || !m.getNodeInfo().getBranchLabel().contains(lab))) m = m.parent(); if (m != null) System.out.println("    AT-LABEL\n" + de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(m.sequent(), env.getServices())); } } }
    System.out.println("OPEN " + p.openGoals().size());
    ProofSaver.saveToFile(Paths.get(a[1]), p);
  }

  static void collectDivs(de.uka.ilkd.key.logic.JTerm t, java.util.LinkedHashSet<de.uka.ilkd.key.logic.JTerm> out, String den) {
    if (t.op().name().toString().equals("div") && t.arity() == 2 && t.sub(1).toString().equals(den) && t.freeVars().isEmpty() && !t.containsJavaBlockRecursive()) out.add(t);
    for (int i = 0; i < t.arity(); i++) collectDivs(t.sub(i), out, den);
  }
  static void divfix(Proof p, KeYEnvironment<?> env, int steps) throws Exception {
    var services = p.getServices(); var tb = services.getTermBuilder();
    de.uka.ilkd.key.rule.Taclet cut = p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name("cut"));
    String den = tb.zTerm(4294967296L).toString();
    String vals = System.getenv("DIVVALS") == null ? "0,-1,1" : System.getenv("DIVVALS");
    List<Goal> todo = new ArrayList<>(); for (Goal g : p.openGoals()) todo.add(g);
    int nok = 0, nfail = 0;
    for (Goal g0 : todo) {
      Goal g = g0; java.util.Set<String> tried = new java.util.HashSet<>();
      while (g != null && p.openGoals().contains(g)) {
        java.util.LinkedHashSet<de.uka.ilkd.key.logic.JTerm> ds = new java.util.LinkedHashSet<>();
        for (var sf : g.sequent()) collectDivs((de.uka.ilkd.key.logic.JTerm) sf.formula(), ds, den);
        de.uka.ilkd.key.logic.JTerm pick = null;
        for (var d : ds) if (!tried.contains(d.toString())) { pick = d; break; }
        if (pick == null) break;
        tried.add(pick.toString());
        boolean ok = false;
        for (String vs : vals.split(",")) {
          de.uka.ilkd.key.rule.NoPosTacletApp app = de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(cut);
          var sv = app.uninstantiatedVars().iterator().next();
          de.uka.ilkd.key.logic.JTerm f = tb.equals(pick, tb.zTerm(Long.parseLong(vs)));
          de.uka.ilkd.key.rule.TacletApp a2 = app.addCheckedInstantiation(sv, f, services, true);
          Node cutNode = g.node();
          ImmutableList<Goal> res = g.apply(a2);
          Goal show = null, use = null;
          for (Goal c : res) { boolean inSucc = false; for (var sf : c.sequent().succedent()) if (sf.formula().equals(f)) inSucc = true; if (inSucc) show = c; else use = c; }
          p.getSettings().getStrategySettings().setMaxSteps(steps);
          env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(show));
          if (isClosedBelow(cutNode, use)) { ok = true; g = use; System.out.println("DIVFIX " + g0.node().serialNr() + " " + de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(pick, services).replaceAll("\\s+"," ") + " = " + vs); break; }
          p.pruneProof(cutNode);
          g = null; for (Goal og : p.openGoals()) if (og.node() == cutNode) g = og;
        }
        if (ok) nok++; else { nfail++; System.out.println("DIVFAIL " + g0.node().serialNr() + " " + de.uka.ilkd.key.pp.LogicPrinter.quickPrintTerm(pick, services).replaceAll("\\s+"," ")); }
      }
    }
    System.out.println("DIVFIX done ok=" + nok + " fail=" + nfail + " open " + p.openGoals().size());
  }
  static boolean isClosedBelow(Node cutNode, Goal use) {
    // show branch closed iff all children of cutNode except the use-goal's branch are closed
    for (int i = 0; i < cutNode.childrenCount(); i++) { Node c = cutNode.child(i); if (use != null && isAncestor(c, use.node())) continue; if (!c.isClosed()) return false; }
    return true;
  }
  static boolean isAncestor(Node a, Node n) { while (n != null) { if (n == a) return true; n = n.parent(); } return false; }

  static de.uka.ilkd.key.rule.TacletApp findApp(Goal g, String name, org.key_project.prover.sequent.SequentFormula sf, boolean antec, Proof p) {
    var sv = p.getServices().getOverlay(g.getLocalNamespaces());
    java.util.ArrayDeque<org.key_project.prover.sequent.PosInOccurrence> st = new java.util.ArrayDeque<>(); st.push(new org.key_project.prover.sequent.PosInOccurrence(sf, org.key_project.logic.PosInTerm.getTopLevel(), antec));
    while (!st.isEmpty()) { var q = st.pop();
      var apps = g.ruleAppIndex().getTacletAppAt(new org.key_project.prover.proof.rulefilter.TacletFilter() { protected boolean filter(org.key_project.prover.rules.Taclet tt) { return tt.name().toString().equals(name); } }, q, sv);
      if (!apps.isEmpty()) { var r = apps.head().tryToInstantiate(sv); if (r != null) return r; }
      var t = q.subTerm(); for (int i = 0; i < t.arity(); i++) st.push(q.down(i)); }
    return null;
  }
  // FIXCA=funcName:taclet  for each open goal, each antecedent formula mentioning funcName: eqSymm (top), then taclet on it
  static void fixca(Proof p, KeYEnvironment<?> env, String spec) {
    String[] q = spec.split(":"); String fn = q[0]; String tn = q[1];
    List<Goal> gl = new ArrayList<>(); for (Goal g : p.openGoals()) gl.add(g);
    for (Goal g0 : gl) { Goal g = g0; int n = 0;
      for (int round = 0; round < 10; round++) {
        org.key_project.prover.sequent.SequentFormula tgt = null;
        for (var sf : g.sequent().antecedent().asList()) { String s = sf.formula().toString(); if (s.contains(fn + "(") && sf.formula().op().name().toString().equals("equals") && !s.startsWith("equals(TRUE")) { tgt = sf; break; } }
        if (tgt == null) break;
        var ap = findApp(g, "eqSymm", tgt, true, p); if (ap == null) break;
        g = g.apply(ap).head();
        org.key_project.prover.sequent.SequentFormula t2 = null; for (var sf : g.sequent().antecedent().asList()) { String s = sf.formula().toString(); if (s.startsWith("equals(TRUE") && s.contains(fn + "(")) t2 = sf; }
        if (t2 == null) break;
        boolean readd = g.ruleAppIndex().tacletIndex().lookup(tn) == null;
        if (readd) { g.ruleAppIndex().tacletIndex().add(de.uka.ilkd.key.rule.NoPosTacletApp.createNoPosTacletApp(p.getInitConfig().lookupActiveTaclet(new org.key_project.logic.Name(tn)))); g.ruleAppIndex().clearIndexes(); }
        var ca = findApp(g, tn, t2, true, p);
        if (ca == null) { System.out.println("FIXCA noapp " + g0.node().serialNr()); break; }
        try { g = g.apply(ca).head(); n++; if (readd) { var ap2 = g.ruleAppIndex().tacletIndex().lookup(tn); if (ap2 != null) { g.ruleAppIndex().tacletIndex().remove(ap2); g.ruleAppIndex().clearIndexes(); } } } catch (Throwable e) { System.out.println("FIXCA crash " + e.toString().substring(0, 80)); break; }
        break;
      }
      if (n > 0) System.out.println("FIXCA " + g0.node().serialNr() + " applied " + n);
    }
  }
}
