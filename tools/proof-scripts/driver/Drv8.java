import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import org.key_project.util.collection.ImmutableList;
import java.nio.file.*;
import java.util.*;

// Drv8 in.proof out.proof dumpdir   env: AUTO="serial:steps,..|all:steps"  SCRIPT=kps SEL=serials(comma)|all
public class Drv8 {
  static String txt(Goal g, KeYEnvironment<?> env) { return de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices()); }
  public static void main(String[] a) throws Exception {
    KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(Paths.get(a[0]));
    Proof p = env.getLoadedProof();
    System.out.println("LOADED open " + p.openGoals().size());
    String scr = System.getenv("SCRIPT"); String sel = System.getenv("SEL");
    if (scr != null) {
      Set<String> ss = sel == null ? null : new HashSet<>(Arrays.asList(sel.split(",")));
      List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g);
      for (Goal g : gs) { if (!p.openGoals().contains(g)) continue;
        if (ss != null && !ss.contains("all") && !ss.contains("" + g.node().serialNr())) continue;
        try { var eng = new de.uka.ilkd.key.scripts.ProofScriptEngine(p); eng.setInitiallySelectedGoal(g); eng.execute(env.getUi(), Paths.get(scr)); }
        catch (Exception e) { System.out.println("SCRIPT ERR " + g.node().serialNr() + " " + e.toString().substring(0, Math.min(300, e.toString().length()))); } }
      System.out.println("SCRIPT done open " + p.openGoals().size());
    }
    String au = System.getenv("AUTO");
    if (au != null) for (String rd : au.split(",")) {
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
      if (System.getenv("PATHS") != null) { StringBuilder sb = new StringBuilder(); Node n = g.node(); while (n != null) { String bl = n.getNodeInfo().getBranchLabel(); if (bl != null) sb.insert(0, " / " + bl); n = n.parent(); } System.out.println("    PATH" + sb);
        String lab = System.getenv("LABEL"); if (lab != null) { Node m = g.node(); while (m != null && (m.getNodeInfo().getBranchLabel() == null || !m.getNodeInfo().getBranchLabel().contains(lab))) m = m.parent(); if (m != null) System.out.println("    AT-LABEL\n" + de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(m.sequent(), env.getServices())); } } }
    System.out.println("OPEN " + p.openGoals().size());
    ProofSaver.saveToFile(Paths.get(a[1]), p);
  }
}
