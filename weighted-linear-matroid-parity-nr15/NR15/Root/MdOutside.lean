import NR15.Root.MdEnvelope
import NR15.Flag.Readout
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

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

def cellSet (n : ℕ) (p : Match.Index) : Site :=
  (Compact.count p.1,tab 0 n (Match.back p),tab 0 n (Match.entry p))

def work (n : ℕ) (κ : Replace.Packet F) (b₀ : Mem Bool) (R : Grid F) : Work F :=
  ((boundPacket n κ,fun _ => 0,b₀,R),cellSet n (Match.index n b₀))

local notation "w₀" => work n κ b₀ R
local notation "η" => Equiv.refl (Fin n)

theorem deployed (n : ℕ) (κ : Replace.Packet F) (b₀ : Mem Bool) (R : Grid F) :
    (work n κ b₀ R).Placed (Equiv.refl (Fin n)) Set.univ := by
  have y := Match.sorted n b₀
  let a := Match.index n b₀
  have e (i : Fin n) :
      (work n κ b₀ R).loc (Equiv.refl (Fin n)) i = (y.renumber.symm i).val :=
    (tab_in 0 (Match.back a) i.isLt).trans (y.located i)
  refine ⟨fun i _ => (e i).trans_lt (y.renumber.symm i).isLt,?_,?_⟩
  · intro i _
    rw [e]
    exact (tab_in 0 (Match.entry a) (y.renumber.symm i).isLt).trans
      ((y.numbered _).trans (congrArg Fin.val (y.renumber.apply_symm_apply i)))
  intro i _
  rw [e]
  have w := y.colors (y.renumber.symm i)
  rw [Equiv.apply_symm_apply] at w
  change b₀ i.val = decide ((y.renumber.symm i).val < Compact.count a.1) at w
  change (y.renumber.symm i).val < Compact.count a.1 ↔ b₀ i.val = true
  rw [w,decide_eq_true_eq]

theorem route (a : Match.Straight n χ κ) (s : ∀ i, b₀ i.val = χ i) :
    (w₀).Guide (η) Set.univ := by
  refine ⟨deployed n κ b₀ R,?_,?_⟩
  · constructor
    · intro k v
      change k < κ.1 at v
      have g : (w₀).1.shape.pin k = (tip k).val :=
        (tab_in 0 (fun k => (κ.2.1.2 k).1) v).trans (a.addr k v)
      rw [g]
      refine mem_filter.mpr ⟨mem_range.mpr (tip k).isLt,?_⟩
      change (tab (fun _ => false) κ.1 (fun k => (κ.2.1.2 k).2.2.2.2) k)
        (tip k).val = true
      rw [tab_in _ _ v]
      exact a.pivot k v
    intro k l u v
    change l < κ.1 at v
    have f (t : ℕ) (h : t < κ.1) (i : ℕ) :
        i ∈ (w₀).1.shape.area t ↔ i < n ∧ places κ t i = true := by
      rw [Grove.area,mem_filter,mem_range]
      change i < n ∧ (tab (fun _ => false) κ.1
        (fun k => (κ.2.1.2 k).2.2.2.2) t) i = true ↔ _
      rw [tab_in _ _ h];rfl
    rcases u.eq_or_lt with rfl|t
    · exact .inl subset_rfl
    rcases a.ordered.monotone _ _ t v with q|q
    · left
      intro i h
      obtain ⟨d,y⟩ := (f _ (t.trans v) i).mp h
      exact (f _ v i).mpr ⟨d,q (show (⟨i,d⟩:Fin n) ∈ zone k from y)⟩
    right
    apply Finset.disjoint_left.mpr
    intro i x y
    obtain ⟨d,h⟩ := (f _ (t.trans v) i).mp x
    exact Set.disjoint_left.mp q (show (⟨i,d⟩:Fin n) ∈ zone l from ((f _ v i).mp y).2) h
  intro k v
  change k < κ.1 at v
  refine ⟨tip k,trivial,a.addr k v,?_,?_⟩
  · have y := a.diag k v
    rw [Old.delta,offset,sub_eq_zero] at y
    change (Γ).col k (tip k) = 1
    simpa [Skew.axis] using y
  intro i y
  change b₀ (tip k).val = b₀ i.val
  rw [s,s,a.color k v _ y]

theorem view (v : k < κ.1) (i : Fin n) :
    i.val ∈ (w₀).1.shape.area k ↔ i ∈ zone k := by
  rw [Grove.area,mem_filter,mem_range]
  change i.val < n ∧ (tab (fun _ => false) κ.1
    (fun k => (κ.2.1.2 k).2.2.2.2) k) i.val = true ↔ _
  rw [tab_in _ _ v,and_iff_right i.isLt]
  rfl

theorem Match_starts (v : Match.Lined χ K R) (a : Alt K)
    (s : ∀ i, b₀ i.val = χ i) :
    (w₀).Fits (η) Set.univ (w₀).view (matrixForm a) := by
  apply (deployed n κ b₀ R).initial
  intro i _ b j _ _
  change b₀ i.val = true at b
  exact (v i j ((s i).symm.trans b)).trans (matrix_at a _ _).symm

theorem travel (a : Match.Straight n χ κ) (K : Form F (Fin n → F))
    (e : t ≤ κ.1) :
    Spin.physical ((Γ).motion K t) = through κ (fun _ => True) (Spin.physical K) t := by
  induction t with
  | zero => rw [start_at];rfl
  | succ t ih =>
    have u : t < κ.1 := e
    have y := a.diag _ u
    rw [Old.delta,offset,sub_eq_zero] at y
    have q : (Γ).col t (tip t) = 1 := by simpa [Skew.axis] using y
    rw [(Γ).follows_motion K _ u (tip t) (a.addr _ u) q,Old.table_step,ih u.le]
    rw [through,through,taken trivial,Matrix.mul_inv_rev,← transport_comp]
    rfl

def viewed (n : ℕ) (κ : Replace.Packet F) (b₀ : Mem Bool) (R : Grid F) (k i j : ℕ) :=
  let x := work n κ b₀ R
  x.result k (x.pos i) (x.pos j)

theorem visible (u : Match.Straight n χ κ) (v : Match.Lined χ K R)
    (a : Alt K) (s : ∀ i, b₀ i.val = χ i)
    (f : χ i = true) (g : χ j = false)
    (r : (w₀).1.shape.First t i.val j.val) :
    viewed n κ b₀ R t i.val j.val = through κ (fun _ => True) K t i j := by
  have w := route (R:=R) u s
  let A := matrixForm a
  have z : (w₀).Fits (η) Set.univ (w₀).view ((Γ).motion A 0) := Match_starts v a s
  have b : (w₀).bit (η) i = true := (s _).trans f
  have h := w.hit z ((Γ).follows_motion A) (Set.mem_univ _) b (Set.mem_univ j) r t
  have d : (w₀).bit (η) j = false := (s _).trans g
  rw [ite_eq_left rfl,d,ite_eq_right Bool.false_ne_true] at h
  change viewed n κ b₀ R t i.val j.val = Spin.physical ((Γ).motion A t) i j at h
  rw [travel u A r.bound,show Spin.physical A = K from Branched.physical_eq a] at h
  exact h

end NR15.Root.Slice
