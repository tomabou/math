import NR15.Root.MdSlice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L


abbrev Frame (F : Type) := Grid F × Grid F × Grid Bool
abbrev Stamp (F : Type) := F × F × Bool

def peek (U : Frame F) (i j : ℕ) : Stamp F := (U.1 i j,U.2.1 i j,U.2.2 i j)

def inject {X : Type} (U : Grid X) (i j : ℕ) (x : X) := store U i (store (U i) j x)

def inscribe (U : Frame F) (i j : ℕ) (x : Stamp F) : Frame F :=
  (inject U.1 i j x.1,inject U.2.1 i j x.2.1,inject U.2.2 i j x.2.2)

def paint (U : Frame F) (x y : Ids) (f : ℕ → ℕ → Stamp F) :=
  scan U fun t W => inscribe W (x.2 (t/y.1)) (y.2 (t%y.1))
    (f (x.2 (t/y.1)) (y.2 (t%y.1)))

def patch (U : Frame F) (x y : Ids) (f : ℕ → ℕ → Stamp F) :=
  paint U x y f (x.1*y.1)

variable {U : Frame F} {X Y : Ids} {f : ℕ → ℕ → Stamp F} {Z : Stamp F}

theorem peek_place (U : Frame F) (i j : ℕ) (z : Stamp F) :
    peek (inscribe U i j z) i j = z := by
  simp [peek,inscribe,inject]

theorem peek_old (U : Frame F) (i j : ℕ) (z : Stamp F)
    (x : i = k → j ≠ l) : peek (inscribe U i j z) k l = peek U k l := by
  by_cases h : k = i
  · subst i
    simp [peek,inscribe,inject,store,Ne.symm (x rfl)]
  simp [peek,inscribe,inject,store,h]

theorem lined (X Y : Ids) (w : t < X.1*Y.1) : t/Y.1 < X.1 ∧ t%Y.1 < Y.1 := by
  have q : 0 < Y.1 := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt w)
  exact ⟨(Nat.div_lt_iff_lt_mul q).mpr w,Nat.mod_lt t q⟩

theorem spot (U : Frame F) (X Y : Ids) (f : ℕ → ℕ → Stamp F) (e : a < X.1)
    (d : b < Y.1) : peek (patch U X Y f) (X.2 a) (Y.2 b) = f (X.2 a) (Y.2 b) := by
  have p := Nat.zero_lt_of_lt d
  have u : a*Y.1+b < X.1*Y.1 :=
    (Nat.add_lt_add_left d _).trans_le (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ e)
  unfold patch
  generalize hm : X.1*Y.1 = m at u ⊢
  clear hm
  induction m with
  | zero => omega
  | succ m ih =>
    rw [paint,scan]
    by_cases r : X.2 (m/Y.1) = X.2 a ∧ Y.2 (m%Y.1) = Y.2 b
    · rw [r.1,r.2,peek_place]
    have z : m ≠ a*Y.1+b := by
      intro t
      rw [t,Nat.mul_comm a Y.1,Nat.mul_add_div p,Nat.div_eq_of_lt d,Nat.add_zero] at r
      exact r ⟨rfl,by simp [Nat.mod_eq_of_lt d]⟩
    rw [peek_old _ _ _ _ (fun x y => r ⟨x,y⟩)]
    exact ih (by omega)

theorem untouched (U : Frame F) (X Y : Ids) (f : ℕ → ℕ → Stamp F)
    (x : ∀ a < X.1, ∀ b < Y.1, X.2 a = k → Y.2 b ≠ l) :
    peek (patch U X Y f) k l = peek U k l := by
  suffices h : ∀ t ≤ X.1*Y.1, peek (paint U X Y f t) k l = peek U k l from h _ le_rfl
  intro t e
  induction t with
  | zero => rfl
  | succ t ih =>
    have v := lined X Y e
    rw [paint,scan,peek_old _ _ _ _ (x _ v.1 _ v.2)]
    exact ih (Nat.le_of_succ_le e)

theorem painted (U : Frame F) (f : ℕ → ℕ → Stamp F)
    {g h : Mem Bool} (a : k < n) (b : l < n) :
    peek (patch U (enumerate g n) (enumerate h n) f) k l =
    if g k && h l then f k l else peek U k l := by
  split
  next v =>
    obtain ⟨s,t⟩ := (Bool.and_eq_true _ _).mp v
    obtain ⟨i,p,rfl⟩ := (enumerate_spec g n).all _ a s
    obtain ⟨j,q,rfl⟩ := (enumerate_spec h n).all _ b t
    exact spot _ _ _ _ p q
  next v =>
    apply untouched
    rintro i p j q rfl rfl
    exact v ((Bool.and_eq_true _ _).mpr
      ⟨((enumerate_spec g n).valid _ p).2,((enumerate_spec h n).valid _ q).2⟩)

theorem paid_patch {B : Type} {next : B → ℕ → ℕ → Stamp F}
    (a : ι → B × Frame F × Ids × Ids) (v : Budget S)
    (x : Fixed F (fun g : (B × ℕ) × ℕ => next g.1.1 g.1.2 g.2))
    (c : ∀ i, (((a i).2.2.1.1 * (a i).2.2.2.1 : ℕ):ℝ) ≤ S i) :
    Paid F a (fun i => patch (a i).2.1 (a i).2.2.1 (a i).2.2.2 (next (a i).1)) S := by
  let A := B × Frame F × Ids × Ids
  have n : Fixed F (fun y : A => y.2.2.1.1 * y.2.2.2.1) := by circuit
  let Y := (A × ℕ) × Frame F
  have i : Fixed F (fun y : Y => y.1.1.2.2.1.2 (y.1.2/y.1.1.2.2.2.1)) := by circuit
  have j : Fixed F (fun y : Y => y.1.1.2.2.2.2 (y.1.2%y.1.1.2.2.2.1)) := by circuit
  have d := ((Fixed.left.fst.fst.pair i).pair j).seq x
  have e : Fixed F (fun g : ((Frame F × ℕ) × ℕ) × Stamp F =>
    inscribe g.1.1.1 g.1.1.2 g.1.2 g.2) := by circuit
  exact n.payScan (Fixed.right.fst) ((((Fixed.right.pair i).pair j).pair d).seq e) a v c

end NR15.Root.Slice
