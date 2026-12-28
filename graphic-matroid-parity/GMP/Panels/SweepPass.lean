import GMP.Panels.SweepLaw
import GMP.Panels.Pass

/-!
# Outcome and complete budget of a capped scalar sweep
-/

namespace GMP.Panels.Commit.Controller

open GMP.Cost Colors Dispatch Stack

variable {S X R : Type} {n : ℕ} {D : Service S} (G : Controller D X R n)

def starting (x : X) (U : Finset ℕ) (j : Log) (u : Front (Fin n)) (s : S) :=
  bills G.owner j G.scheme (G.dates x) U + (4*G.entryPrice+68)*n +
    (G.catalog x).credit u s + 5*(n*n.log2) + ((G.catalog x).price+9)*n +
    G.tariff*(4*n)

def charges (x : X) (U : Finset ℕ) (j : Log) (u : Front (Fin n)) (s : S)
    (queries successes : ℕ) :=
  G.starting x U j u s + 9 + 3*(G.height+1) + (G.tariff+35)*queries +
    (G.tariff*G.height + G.movePrice + 443*(G.height+1) + 4 + 2*G.entryPrice*G.height*G.height)*successes

def launch (cap : ℕ) (q : Buffer) (m : Mask) (j : Log)
    (t : Timing) (b : Book) (s : Desk S) : Stack.Input (Aux × S) :=
  (((G.height,cap),q),((((j,t),b),s.1),s.2),G.labels,m)

def Completed (x : X) (U : Finset ℕ) (j : Log) (u : Front (Fin n)) (s : S)
    (xs : Traces n) (cap : ℕ) (m : Mask) (z : Run (Stack.Result (Aux × S))) : Prop :=
  ∃ y V v a k t c s' ps, Ready G y V v a k t c s' ∧
    G.arena.History (x,U) ps (y,V) ∧
    z.1 = ((work a k t c s',G.labels,G.arena.applied m ps),ps.length) ∧
    ps.length ≤ cap ∧ (ps.length < cap → G.arena.Exhausts (y,V) xs) ∧
    z.2 + (G.catalog y).credit v s'.1 ≤ G.charges x U j u s xs.length ps.length

variable {G} {x : X} {j : Log} {b : Book} {a : Buffer} {s : Desk S}
  {u : Front (Fin n)} {U : Finset ℕ} {t : Timing} {xs : Traces n} {program : Trial (Aux × S)}

theorem System.starting (A : System G) (good : G.good x)
    (U : Finset ℕ) (u : Front (Fin n)) (j : Log) (t : Timing) (b : Book) (s : Desk S) :
    fund (G.arena.catalog (x,U)) u ((((j,t),b),s.1),s.2) ≤ G.starting x U j u s.1 := by
  have h := A.rate x good
  have pay := Colors.reserve_le (G.catalog x) u
  have stay : u.mass ≤ 2*n := by simpa only [Fintype.card_fin] using u.mass_le
  have wallet := Nat.mul_le_mul_left (4*G.entryPrice+68) (wallet_le b G.order)
  have rank := Nat.mul_le_mul h (show 2*u.mass ≤ 4*n by omega)
  change G.arena.account (x,U) u (work #[] j t b s) ≤ _
  rw [account]
  unfold Controller.starting savings fund potential
  omega

theorem System.pass (A : System G) (runs : G.arena.Runs program) (good : G.good x)
    (layout : G.stored x j b) (timing : Timing.Present G.scheme G.ranks (G.dates x) U t)
    (tied : (G.seed x).Refines u) (fit : Fits (G.catalog x) u s)
    (acc : (G.virtual x).Accurate u)
    (schedule : G.arena.Scheduled a 0 xs) (length : xs.length = a.size) (m : Mask) (cap : ℕ)
    (cover : cap ≤ G.fuel x) :
    G.Completed x U j u s.1 xs cap m ((Stack.pass program).run (G.launch cap a m j t b s)) := by
  have fit' : Fits (G.arena.catalog (x,U)) u ((((j,t),b),s.1),s.2) :=
    Frame.fits.mpr ⟨⟨⟨layout,timing⟩,tied⟩,fit⟩
  obtain ⟨⟨y,V⟩,v,ps,ok,history,mask,total,bound,under,pay⟩ :=
    runs.pass (x := (x,U)) good fit' acc schedule length m cap cover
  let z := (Stack.pass program).run (G.launch cap a m j t b s)
  let r := z.1.1.1
  let k := r.1.1.1.1.1
  let t' := r.1.1.1.1.2
  let c := r.1.1.1.2
  let s' : Desk S := (r.1.1.2,r.1.2)
  have final : Ready G y V v r.2 k t' c s' := present.mp ok
  refine ⟨y,V,v,r.2,k,t',c,s',ps,final,history,Prod.ext (Prod.ext rfl mask) total,bound,under,?_⟩
  have start := A.starting good U u j t b s
  have unit : G.arena.success =
      G.tariff*G.height + G.movePrice + 443*(G.height+1) + 4 + 2*G.entryPrice*G.height*G.height := by
    simp only [Arena.success,arena,fee]
    omega
  have stop : (G.catalog y).credit v s'.1 ≤ G.arena.account (y,V) v r := by
    change _ ≤ G.arena.account (y,V) v (work r.2 k t' c s')
    rw [account]
    unfold fund potential
    omega
  rw [unit] at pay
  apply le_trans (Nat.add_le_add_left stop _)
  apply le_trans pay
  unfold charges
  exact Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right start _) _) _) _

end GMP.Panels.Commit.Controller
