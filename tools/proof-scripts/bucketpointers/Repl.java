import de.uka.ilkd.key.control.*;
import de.uka.ilkd.key.proof.*;
import de.uka.ilkd.key.proof.io.ProofSaver;
import de.uka.ilkd.key.speclang.Contract;
import org.key_project.key.cli.prove.HeadlessProver;
import java.nio.file.*;
import java.io.*;
import java.util.*;

public class Repl {
  static void show(Proof p, KeYEnvironment<?> env, boolean full, int w) {
    System.out.println("OPEN " + p.openGoals().size());
    int n = 0;
    for (de.uka.ilkd.key.proof.Goal g : p.openGoals()) {
      String s = de.uka.ilkd.key.pp.LogicPrinter.quickPrintSequent(g.sequent(), env.getServices());
      if (n == 0 && full) { System.out.println("GOAL " + g.node().serialNr() + "\n" + s); }
      else {
        int i = s.lastIndexOf("==>");
        System.out.println("GOAL " + g.node().serialNr() + " SUCC " + (i >= 0 ? s.substring(i).replaceAll("\\s+", " ") : s.replaceAll("\\s+"," ")));
      }
      n++;
      if (n > w) break;
    }
    System.out.println("END");
    System.out.flush();
  }
  public static void main(String[] a) throws Exception {
    Path load = Paths.get(a[0]); String cname = a[1];
    KeYEnvironment<DefaultUserInterfaceControl> env = KeYEnvironment.load(load);
    Contract c = null;
    for (Contract k : env.getServices().getSpecificationRepository().getAllContracts())
      if (k.getName().equals(cname)) c = k;
    if (c == null) { System.out.println("NO CONTRACT"); System.exit(3); }
    Proof p = HeadlessProver.createProof(env, c);
    System.out.println("READY"); System.out.flush();
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
    StringBuilder cur = new StringBuilder();
    String line;
    while ((line = in.readLine()) != null) {
      if (line.equals("QUIT")) break;
      if (line.startsWith("SAVE ")) { ProofSaver.saveToFile(Paths.get(line.substring(5).trim()), p); System.out.println("SAVED OPEN=" + p.openGoals().size()); System.out.flush(); continue; }
      if (line.equals("FULL") || line.equals("SHORT")) { show(p, env, line.equals("FULL"), 12); continue; }
      if (line.equals("GO")) {
        String sc = cur.toString(); cur.setLength(0);
        Path tmp = Files.createTempFile("repl", ".kps"); Files.writeString(tmp, sc);
        try {
          de.uka.ilkd.key.scripts.ProofScriptEngine eng = new de.uka.ilkd.key.scripts.ProofScriptEngine(p);
          eng.execute(env.getUi(), tmp);
          System.out.println("OK");
        } catch (Throwable e) { System.out.println("SCRIPT ERR " + String.valueOf(e.getMessage()).split("\n")[0]); Throwable t = e; while (t.getCause()!=null && t.getCause()!=t) { t=t.getCause(); System.out.println("CAUSE " + String.valueOf(t.getMessage()).split("\n")[0]); } }
        show(p, env, false, 12);
        continue;
      }
      cur.append(line).append("\n");
    }
    System.exit(0);
  }
}
