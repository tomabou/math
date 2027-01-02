import NR15.Root.MdIllume
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Compact NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {p : Index} {χ : Fin n → Bool}
  {u₀ : Mem Bool} {κ' : Replace.Packet F}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


open NR15.Hull
variable {b₀ : Mem Bool}
local notation "d₀" => Compact.count (Prod.fst (index n b₀))
local notation "φ" => convert n (index n b₀) κ
local notation "ζ" => addresses n (index n b₀) p₀
local notation "mask₀" => marks n (index n b₀) m
local notation "ρ₀" => Correct.renumber (sorted n b₀)
local notation "R₀" => sorted n b₀

theorem tab_agrees {X : Type} (a : X) {f g : ℕ → X} (k : ℕ)
    (e : ∀ i < k, f i = g i) : tab a k f = tab a k g := by
  funext i
  rcases lt_or_ge i k with t|t
  · rw [tab_in _ _ t,tab_in _ _ t,e _ t]
  rw [tab_out _ _ t,tab_out _ _ t]

theorem enum_agrees {f g : Mem Bool} (k : ℕ)
    (e : ∀ i < k, f i = g i) : enumerate f k = enumerate g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have y := ih (fun i v => e i (v.trans (Nat.lt_succ_self _)))
    change (if f k then pushId k (enumerate f k) else enumerate f k) =
      (if g k then pushId k (enumerate g k) else enumerate g k)
    rw [y,e _ (Nat.lt_succ_self _)]

theorem marked_in (s : ∀ i : Fin n, m i.val = true ↔ μ i) (κ : Replace.Packet F)
    (k : ℕ) : Spur.mentioned n κ m k = true ↔ Reel.flagged κ μ k := by
  rw [Spur.mentioned,decide_eq_true_eq]
  have f := enumerate_spec (fun i => m i && places κ k i) n
  constructor
  · intro w
    obtain ⟨a,g⟩ := f.valid 0 w
    obtain ⟨u,w⟩ := Bool.and_eq_true _ _ |>.mp g
    exact ⟨⟨_,a⟩,w,(s _).mp u⟩
  rintro ⟨i,b,a⟩
  have c : m i.val && places κ k i.val := Bool.and_eq_true _ _ |>.mpr ⟨(s _).mpr a,b⟩
  obtain ⟨j,l,_⟩ := f.all _ i.isLt c
  exact Nat.zero_lt_of_lt l

namespace Calm
variable (h : Calm n N H M Q b₀ κ D p₀ μ m)
include h

theorem agree (q : ℕ) (r : t < D.1) :
    boundary n (φ) D (mask₀) q t = boundary n κ D m q t := by
  have y : ask n (φ) D (mask₀) q t = ask n κ D m q t := by
    funext k
    rcases le_or_gt (cut D (t+1)) k with v|v
    · simp [Hull.ask,v]
    have e : k < κ.1 := v.trans_le (h.strip.blocks.upper r)
    obtain ⟨_,g,_⟩ := h.given
    have a : Spur.mentioned n (φ) (mask₀) k = Spur.mentioned n κ m k :=
      Bool.eq_iff_iff.mpr ((g.mentioned k).trans (((R₀).flagged e).trans
        (marked_in h.bits κ k).symm))
    rw [Hull.ask,Hull.ask,a,Spur.level,Spur.level,(R₀).size_eq e]
  rw [Hull.boundary,Hull.boundary,y]
  rfl

theorem layers_eq (q : ℕ) : layers n (φ) D (mask₀) q = layers n κ D m q := by
  have x : sources n (φ) D (mask₀) q = sources n κ D m q := by
    apply enum_agrees
    intro i v
    simp only [Hull.Active,h.agree q v,h.agree (q+1) v]
  rw [layers,layers]
  rw [x]
  refine Prod.ext rfl (tab_agrees _ _ ?_)
  intro t e
  have r := ((enumerate_spec (Active n κ D m q) D.1).valid _ e).1
  change (sources n κ D m q).2 t < D.1 at r
  simp only [Hull.record,h.agree q r,h.agree (q+1) r]

theorem compressed (L : Hull.Layers) (u : ∀ k < L.1, start L k ≤ stop L k)
    (v : ∀ k < L.1, stop L k < κ.1) :
    Hull.compact n (φ) L (ζ) = convert n (index n b₀) (Hull.compact n κ L p₀) := by
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl (tab_agrees _ _ ?_)) (tab_agrees _ _ ?_))
  · intro k a
    change Hull.text (φ) L k = notice n _ ((Hull.compact n κ L p₀).2.1.2 k)
    rw [Hull.header a,Hull.text,Hull.text,observed ((u k a).trans_lt (v k a)),
      observed (v k a)]
    rfl
  intro k a
  apply tab_agrees
  intro j s
  let i : Fin n := ⟨j,s⟩
  have g := v _ a
  have z : (i.val = Spur.point (φ) (stop L k)) ↔
      (ρ₀ i).val = Spur.point κ (stop L k) := by
    rw [(R₀).note g,show Spur.point κ (stop L k) = (tip (stop L k)).val from h.addr _ g,
      (R₀).located,Fin.val_inj,Equiv.eq_symm_apply,Fin.val_inj]
  change Hull.read n (φ) L (ζ) k i.val = (Hull.compact n κ L p₀).2.2 k (ρ₀ i).val
  rw [Hull.compact]
  dsimp only
  rw [rectangle_in _ a (ρ₀ i).isLt]
  have y : Hull.address n L (ζ) k i.val = Hull.address n L p₀ k (ρ₀ i).val :=
    address_eq (index n b₀) p₀ _ i
  simp only [Hull.read,z,y]
  split
  · rfl
  split
  next x =>
    have w := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp x).2
    exact (R₀).column (w.trans_lt g) i
  rfl

theorem band_eq (q : ℕ) :
    bandPacket n (φ) D (ζ) (mask₀) q = convert n (index n b₀) (bandPacket n κ D p₀ m q) := by
  obtain ⟨_,g,_⟩ := h.given
  have a := g.layers_ok q
  have y (k) (u : k < (layers n (φ) D (mask₀) q).1) := a.bound g u
  have t := a.nonempty
  rw [h.layers_eq] at y t
  rw [bandPacket,bandPacket,h.layers_eq,h.compressed _ t y]

end Calm

end NR15.Root.Match
