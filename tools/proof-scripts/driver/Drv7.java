import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.speclang.Contract;
import org.key_project.key.cli.prove.HeadlessProver;
import org.key_project.util.collection.ImmutableList;
import java.nio.file.*;
import java.util.*;

// Drv7 loadfile contract budgets(comma) out.proof
// env SCRIPT=<kps> FLT=<substr>: after rounds, run script on open goals whose sequent contains FLT (or all)
public class Drv7 {
  static String txt(Goal g, KeYEnvironment<?> env) { return de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices()); }
  public static void main(String[] a) throws Exception {
    KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(Paths.get(a[0]));
    Contract c = null;
    for (Contract k : env.getServices().getSpecificationRepository().getAllContracts()) if (k.getName().equals(a[1])) c = k;
    if (c == null) { System.out.println("NO CONTRACT " + a[1]); System.exit(2); }
    Proof p = HeadlessProver.createProof(env, c);
    String[] bs = a[2].split(",");
    for (int r = 0; r < bs.length && !p.closed(); r++) {
      p.getSettings().getStrategySettings().setMaxSteps(Integer.parseInt(bs[r]));
      List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g);
      for (Goal g : gs) { if (g.node().isClosed() || !p.openGoals().contains(g)) continue;
        env.getUi().getProofControl().startAndWaitForAutoMode(p, ImmutableList.of(g)); }
      System.out.println("ROUND " + r + " open " + p.openGoals().size());
      if (System.getenv("DUMP") != null) for (Goal g : p.openGoals()) { String t = txt(g, env); int k = t.indexOf("==>"); String su = t.substring(k).replaceAll("\\s+"," "); System.out.println("  G " + g.node().serialNr() + " len=" + t.length() + " " + su.substring(0, Math.min(400, su.length()))); }
      System.out.flush();
    }
    String scr = System.getenv("SCRIPT");
    if (scr != null) {
      String flt = System.getenv("FLT");
      List<Goal> gs = new ArrayList<>(); for (Goal g : p.openGoals()) gs.add(g);
      for (Goal g : gs) { if (!p.openGoals().contains(g)) continue;
        if (flt != null && !txt(g, env).replaceAll("\\s+"," ").contains(flt)) continue;
        try { var eng = new de.uka.ilkd.key.scripts.ProofScriptEngine(p); eng.setInitiallySelectedGoal(g); eng.execute(env.getUi(), Paths.get(scr)); }
        catch (Exception e) { System.out.println("SCRIPT ERR " + e.toString().substring(0, Math.min(300, e.toString().length()))); } }
      System.out.println("SCRIPT done open " + p.openGoals().size());
    }
    int open = p.openGoals().size();
    System.out.println("OPEN " + open);
    for (Goal g : p.openGoals()) System.out.println("GOAL " + g.node().serialNr() + "\n" + txt(g, env));
    ProofSaver.saveToFile(Paths.get(a[3]), p);
    System.exit(open == 0 ? 0 : 1);
  }
}
