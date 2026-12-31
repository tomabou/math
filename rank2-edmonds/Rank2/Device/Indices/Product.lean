import Rank2.Device.Indices.Access
import Rank2.UniformMM.Arrays

/-! All matrix products dispatched by the finite generator, including
the direct cutoff, have zero growth on natural-number payloads. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.Device.Indices.Array
open UniformMM UniformMM.Emission
variable {A B C : UniformMM.Shape} {Y : Yield} {d b a n i j k r h w q : ℕ}

def Flat (p : Emission A Y) := ∀ b, budget p.tape b = b

theorem Flat.charge {p : Emission A Y} (e : Flat p) (a : ℕ) :
    Flat (p.charge a) := e
theorem ident : Flat (Emission.arg (A:=A)) := fun _ => rfl
theorem left : Flat (Emission.fst (A:=A) (B:=B)) := fun _ => rfl
theorem right : Flat (Emission.snd (A:=A) (B:=B)) := fun _ => rfl
theorem null : Flat (Emission.zero (A:=A)) := fun _ => rfl

theorem Flat.seq {p : Emit A B} {q : Emit B C} (e : Flat p) (f : Flat q) :
    Flat (p.seq q) := by
  intro b
  change max (budget p.tape b) (budget q.tape (retain B (budget p.tape b))) = b
  rw [e b,f]
  exact max_eq_left (retain_le _ _)

theorem Flat.pair {p : Emit A B} {q : Emit A C} (e : Flat p) (f : Flat q) :
    Flat (p.pair q) := by
  intro b
  change max (budget p.tape b) (budget q.tape b) = b
  rw [e b,f b,max_self]

theorem Flat.op {p q : Emit A .num} (e : Flat p) (f : Flat q) (o : Arith) :
    Flat (Emission.op o p q) := by
  intro b
  change max (budget p.tape b) (budget q.tape b) = b
  rw [e b,f b,max_self]

theorem Flat.fetch {p : Emit A (.arr n B)} (e : Flat p) (i : Fin n) :
    Flat (p.fetch i) := e

theorem Flat.get {p : Emit A (Grid h w)} (e : Flat p) (i : Fin h) (j : Fin w) :
    Flat (p.get i j) := e

theorem tabular {f : Fin n → Emit A B} (e : ∀ i, Flat (f i)) :
    Flat (Emission.tab f) := by
  suffices ∀ k (hk : k ≤ n), Flat (rows f k hk) from this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro hk b
    change max (budget (rows f k _).tape b) (budget (f ⟨k,hk⟩).tape b) = b
    rw [ih _ b,e _ b,max_self]

theorem cells {f : Fin h → Fin w → Emit A .num} (e : ∀ i j, Flat (f i j)) :
    Flat (matrix f) := tabular (fun i => tabular (e i))

theorem Flat.scale {p : Emit A .num} (e : Flat p) (z : ℤ) : Flat (times z p) := by
  have ht (k : ℕ) : Flat (repeatAdd p k) := by
    induction k with
    | zero => exact null.charge _
    | succ k ih => exact (e.op ih .add).charge _
  unfold times
  split
  · exact (null.op (ht _) .sub).charge _
  exact (ht _).charge _

theorem fold_sum {f : Fin n → Emit A .num} (e : ∀ i, Flat (f i)) :
    Flat (sum f) := by
  suffices ∀ k (hk : k ≤ n), Flat (fold f k hk) from this _ le_rfl
  intro k
  induction k with
  | zero => intro;exact null.charge _
  | succ k ih =>
    intro hk
    exact ((ih (Nat.le_of_succ_le hk)).op (e ⟨k,hk⟩) .add).charge _

theorem blended (T : Tensor r i k) (l : Fin r)
    {p : Emit A (Grid (i*h) (k*q))} (e : Flat p) : Flat (blend T l p) := by
  unfold blend
  refine cells fun a b => fold_sum fun x => ?_
  unfold blendTerm
  exact ((e.get _ _).scale _).charge _

theorem assembled (T : Tensor r i j) (h w : ℕ) : Flat (assemble T h w) := by
  unfold assemble
  refine cells fun i j => ?_
  unfold place
  apply Flat.charge
  exact fold_sum fun l => (((ident.fetch l).get _ _).scale _).charge _

theorem layered (T : Rules i j k r) {p : Product h w q} (e : Flat p) :
    Flat (level T p) := by
  unfold level block
  refine Flat.seq (tabular fun l => ?_) (assembled _ _ _)
  exact ((blended _ _ left).pair (blended _ _ right)).seq e

theorem generated (T : Rules i j k r) (s : ℕ) : Flat (tower T s).prog := by
  induction s with
  | zero =>
    rw [tower]
    exact (cells fun _ _ => (left.get _ _).op (right.get _ _) .mul).charge _
  | succ s ih =>
    rw [tower,next_eq]
    exact (layered T ih).charge _

theorem Flat.resize {p : Emit A (Grid h w)} (e : Flat p) (i j : ℕ) :
    Flat (UniformMM.resize i j p) := by
  unfold UniformMM.resize
  refine Flat.charge (cells fun x y => ?_) _
  unfold cell
  split
  · split
    · exact (e.get _ _).charge _
    exact null.charge _
  exact null.charge _

theorem multiplied (C : Config) (n h w q : ℕ) : Flat (C.build n h w q) := by
  unfold Config.build dispatch
  split
  · unfold direct
    exact (cells fun _ _ => fold_sum fun _ =>
      (left.get _ _).op (right.get _ _) .mul).charge _
  apply Flat.charge
  dsimp only [Config.recursive,wrap]
  apply Flat.charge
  exact ((((left.resize _ _).pair (right.resize _ _)).seq
    (generated _ _)).seq (ident.resize _ _))

variable {K : Type}

theorem live_array (M : Array2 K h w) (hh : h ≤ d) (hw : w ≤ d) :
    Live d b (Grid h w) M :=
  ⟨hh,fun _ => ⟨hw,fun _ => trivial⟩⟩

/-- No assumptions on the multiplication rules or input matrices.
The vector bound includes both supplied dimensions and measured work. -/
theorem product [Field K] [DecidableEq K] (C : Config) (n : ℕ)
    (f : K → ℕ) (X : Array2 K h q) (Y : Array2 K q w) :
    Checked f (max h (max w (max q (C.run n f X Y).work))) 0
      (C.build n h w q).tape (X,Y) := by
  let d := max h (max w (max q (C.run n f X Y).work))
  have h₁ : h ≤ d := le_max_left ..
  have h₂ : w ≤ d := (le_max_left ..).trans (le_max_right ..)
  have h₃ : q ≤ d := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hh : (C.build n h w q).work ≤ d :=
    (Nat.le_add_right ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans (le_max_right ..)))
  exact (emitted f (C.build n h w q) (x:=(X,Y)) (d:=d) (b:=0)
    ⟨live_array _ h₁ h₃,live_array _ h₃ h₂⟩ hh).mono (multiplied C n h w q 0).le

end Rank2.Device.Indices.Array
