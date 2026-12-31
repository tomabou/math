import NR53.GustTarget
import NR53.RecallTable
import NR53.TraceGridRead
import NR53.AlarmSweepCost
import NR53.GustOnce
import NR53.TraceGridCandidate

/-! A single direction is decoded once, using a charged normalized read followed by elementary scalar arithmetic. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}
open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}
variable {Shots : I → Shot F} {Prev : I → Mem Recall.Label}

theorem fixed_breadth {m n j : X → ℕ} (a : Fixed F m) (b : Fixed F n) (u : Fixed F j) :
    Fixed F (fun x => breadth (m x) (n x) (j x)) := .by_test (u.lt a) b a

theorem fixed_shot {n j : X → ℕ} {p : X → Cue.Pool} {a : X → Sample F}
    (c : Fixed F n) (i : Fixed F j) (t : Fixed F p) (v : Fixed F a) :
    Fixed F (fun x => shot (n x) (j x) (p x) (a x)) := by
  have m := ((c.inc (.num 1)).times (t.snd.snd.fst.get i)).inc i
  have z := ((Fixed.num 2).times m).inc (.num 2)
  exact i.pair (v.fst.fst.fst.pair ((fixed_scalar i v).pair (z.pair (i.inc (.num 2)))))

theorem paid_shoot (a : Paid F r S T) (b : Paid F r q T) (j : Paid F r J T)
    (h : Budget T) (e : ∀ i, (queryRate (S i):ℝ) ≤ T i) :
    Paid F r (fun i => shoot (S i) (q i) (J i)) T :=
  ((a.snd.fst.fst.fst.fst.pair j).pair (b.pair (paid_inspect a j e))).thenFixed
    (fixed_shot Fixed.left.fst Fixed.left.snd Fixed.right.fst Fixed.right.snd) h

theorem fixed_candidate {a : X → Front.Data F} {b : X → Shot F} {k : X → ℕ}
    (u : Fixed F a) (v : Fixed F b) (j : Fixed F k) :
    Fixed F (fun x => candidate (a x) (b x) (k x)) := by
  have e := (edge_cost u j v.fst).sub (v.snd.snd.fst.mul (edge_cost u j v.snd.fst))
  exact .by_test e.isZero Recall.fixed_none v.snd.snd.snd

/-! Evaluate each entry test directly on the plate, and charge the two scalar reads at its width. -/
theorem paid_candidate (a : Paid F r S T) (b : Paid F r Shots T) (j : Paid F r J T)
    (e : ∀ i, ((S i).2.2.2:ℝ)+1 ≤ T i) :
    Paid F r (fun i => candidate (picture (S i)) (Shots i) (J i)) T := by
  have p := Fixed.var (F:=F) (X:=(Surface F × Shot F × ℕ) × Grid F)
  have g := p.fst.fst.snd.fst.fst
  have f := g.fst.pair (g.snd.fst.pair (p.snd.pair g.snd.snd.snd))
  have k := fixed_candidate f p.fst.snd.fst p.fst.snd.snd
  have w := one_cell k (.pair (.nat 0) (.nat 0))
    (fun i => (S i,Shots i,J i)) (fun i => (S i).2.2.1) (fun i => (S i).2.2.2)
  exact (((a.pair (b.pair j)).pair a.snd.snd.fst).pair a.snd.snd.snd).seq (w.mono e)

theorem paid_widen (a : Paid F r S T) (b : Paid F r Shots T) (x : Paid F r Prev T)
    (j : Paid F r J T) (h : Budget T) (e : ∀ i, (J i:ℝ)*(((S i).2.2.2:ℝ)+1) ≤ T i) :
    Paid F r (fun i => widen (picture (S i)) (Shots i) (Prev i) (J i)) T := by
  apply (a.pair (b.pair (x.pair j))).seq
  let v := fun i => ((S i).2.2.2:ℝ)+1
  have u : Budget v := fun _ => by simp [v]
  let step := fun i k (g : Mem Recall.Label) =>
    store g k (Recall.sooner (g k) (candidate (picture (S i)) (Shots i) k))
  refine Alarm.simple_scan Prev step h u e Paid.input.snd.snd.snd Paid.input.snd.snd.fst ?_
  let z := fun k : Tick J => (((S k.1,Shots k.1,Prev k.1,J k.1),k.2.val),
    scan (Prev k.1) (step k.1) k.2.val)
  have p := Paid.input (F:=F) (a:=z) (T:=fun k => v k.1)
  have d := paid_candidate p.fst.fst.fst p.fst.fst.snd.fst p.fst.snd (fun _ => le_rfl)
  exact (p.snd.pair (p.fst.snd.pair d)).thenFixed
    (Fixed.left.put Fixed.right.fst (Recall.fixed_sooner (Fixed.left.get Fixed.right.fst)
      Fixed.right.snd)) (fun k => u k.1)

/-! Each insertion is paid for once, followed by at most its charged number of row tests. -/
def fare (z : Surface F) (j : ℕ) :=
  Reserve.count (rowsOf z) (lengthOf z) j * queryRate z

theorem fare_eq (z : Surface F) (j : ℕ) :
    fare z j = (breadth (rowsOf z) (lengthOf z) j+1)*queryRate z := by
  unfold fare Reserve.count breadth
  split <;> rfl

theorem rate_lower (z : Surface F) : z.2.2.2+1 ≤ queryRate z := Nat.le_add_left ..

theorem fare_lower (z : Surface F) (j : ℕ) : queryRate z ≤ fare z j := by
  rw [fare_eq,Nat.succ_mul]
  exact Nat.le_add_left ..

theorem fare_pos (z : Surface F) (j : ℕ) : 1 ≤ (fare z j:ℝ) := by
  exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _)).trans ((rate_lower z).trans (fare_lower z j))

theorem paid_stage (a : Paid F r S T) (b : Paid F r q T) (x : Paid F r Prev T)
    (j : Paid F r J T) (e : ∀ i, (fare (S i) (J i):ℝ) ≤ T i) :
    Paid F r (fun i => stage (S i) (q i) (Prev i) (J i)) T := by
  have h : Budget T := fun i => (fare_pos ..).trans (e i)
  have u := paid_shoot a b j h (fun i => (Nat.cast_le.mpr (fare_lower ..)).trans (e i))
  have w := (a.snd.fst.fst.fst.pair j).thenFixed
    (fixed_breadth Fixed.left.snd Fixed.left.fst Fixed.right) h
  refine paid_widen a u x w h (fun i => le_trans ?_ (e i))
  rw [fare_eq,← Nat.cast_one,← Nat.cast_add,← Nat.cast_mul,Nat.cast_le]
  exact Nat.mul_le_mul (Nat.le_succ _) (rate_lower _)

/-! Loop over the compact list only. Its transaction cost is the sum of the individual widths. -/
theorem paid_foldShots (a : Paid F r S T) (b : Paid F r q T) (d : Paid F r D T)
    (h : Budget T) (e : ∀ i, ((volumeOf (rowsOf (S i)) (lengthOf (S i)) (D i) *
      queryRate (S i):ℕ):ℝ) ≤ T i) :
    Paid F r (fun i => foldShots (S i) (q i) (D i)) T := by
  apply (a.pair (b.pair d)).seq
  let n := fun i => (D i).1
  let s := fun i k => foldShots (S i) (q i) (k,(D i).2)
  let v := fun i k => (fare (S i) ((D i).2 k):ℝ)
  have m (i : I) : ∑ k ∈ range (n i), v i k ≤ (1:ℕ)*T i := by
    rw [Nat.cast_one,one_mul]
    simpa only [v,n,fare,volumeOf,sum_mul,Nat.cast_sum] using e i
  apply Paid.amortized (n:=n) (s:=s) (U:=v) h (fun _ _ _ => fare_pos ..) 1 m
    Paid.input.snd.snd.fst (Recall.fixed_none.empty.paid _ h)
  let z := fun j : Tick n => (((S j.1,q j.1,D j.1),j.2.val),s j.1 j.2.val)
  have p := Paid.input (F:=F) (a:=z) (T:=fun j => v j.1 j.2.val)
  have y := p.fst.fst
  have k := (y.snd.snd.snd.pair p.fst.snd).thenFixed (Fixed.left.get Fixed.right)
    (fun _ => fare_pos ..)
  exact paid_stage y.fst y.snd.fst p.snd k (fun _ => le_rfl)

/-! Deduplication is explicitly executed before the variable-length inner loops. -/
def entries (z : Surface F) (p : Cue.Pool) := foldShots z p (once p)
def tabWork (z : Surface F) (p : Cue.Pool) :=
  p.2.1.1 + volumeOf (rowsOf z) (lengthOf z) (once p) * queryRate z + 1

theorem paid_entries (a : Paid F r S T) (b : Paid F r q T)
    (e : ∀ i, (tabWork (S i) (q i):ℝ) ≤ T i) :
    Paid F r (fun i => entries (S i) (q i)) T := by
  have h : Budget T := fun i => le_trans (by rw [← Nat.cast_one,Nat.cast_le];unfold tabWork;omega)
    (e i)
  have d := paid_once h b (fun i => le_trans
    (Nat.cast_le.mpr (by unfold tabWork;omega)) (e i))
  exact paid_foldShots a b d h fun i => le_trans (Nat.cast_le.mpr (by unfold tabWork;omega)) (e i)

theorem entries_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Surface F × Cue.Pool) (Mem Recall.Label)) (C : ℕ), ∀ z q,
      (p.run (z,q)).1 = entries z q ∧ (p.run (z,q)).2 ≤ C*tabWork z q := by
  let a := Paid.input (F:=F) (a:=id (α:=Surface F × Cue.Pool)) (T:=fun z => (tabWork z.1 z.2:ℝ))
  obtain ⟨p,C,t⟩ := paid_entries a.fst a.snd (fun _ => le_rfl)
  exact ⟨p,C,fun z q => ⟨(t (z,q)).1,by exact_mod_cast
    (show ((p.run (z,q)).2:ℝ) ≤ C*(tabWork z q:ℝ) from (t (z,q)).2)⟩⟩

end NR53.Reserve.Strand
