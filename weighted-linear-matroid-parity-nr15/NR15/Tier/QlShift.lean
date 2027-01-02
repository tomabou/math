import NR15.Tier.QkRecord
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}
variable {κ₁ : Archive F I} {ρ : I → I} {α : Upper I} {π₀ : I → ℤ}


def marks (L Δ : Set I) := univ.filter (fun i => i ∈ L ∧ i ∈ Δ)

structure Regraded (κ κ₁ : Archive F I) (β : ℤ) (π₀ : I → ℤ) (Δ : Set I) : Prop where
  count : κ₁.count = κ.count
  zones : ∀ i < κ.count, ∀ a, κ₁.zone i a ↔ κ.zone i a
  lengths : ∀ i < κ.count, lengthAt κ₁ i = lengthAt κ i
  starts : ∀ i < κ.count, ∀ Z, Z.Nodup → Exactly Δ {a | κ.zone i a} Z →
    beginAt κ₁ i = beginAt κ i - β*weight π₀ Z

theorem Regraded.id (κ : Archive F I) (π₀ : I → ℤ) (Δ : Set I) :
    Regraded κ κ 0 π₀ Δ :=
  ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,by intros;simp⟩

def Touches (κ : Archive F I) (c : ℕ → Option ℤ) (Δ : Set I) :=
  ∀ k < κ.count, c k ≠ none → ∃ i ∈ Δ, κ.zone k i

def Cost (κ : Archive F I) (c : ℕ → Option ℤ) (m t : ℕ) :=
  ∑ i ∈ Ico m t, tally κ c i

def Ended (κ : Archive F I) (c : ℕ → Option ℤ) (m t : ℕ) (θ : Option ℤ) :=
  ∀ i ∈ Ico m t, ∀ j, t ≤ j → Edge κ i j →
    lower (c i) (lengthAt κ i) = c j → lower (c i) (lengthAt κ i) = θ

theorem Ended.root (κ : Archive F I) (c : ℕ → Option ℤ) (m : ℕ) :
    Ended κ c m κ.count none := by
  intro i _ j b h
  obtain ⟨a,_,_,l,_⟩ := h
  omega

theorem translated (g : Regraded κ κ₁ β π₀ Δ) (a : κ.Span m n L) (e : n ≤ κ.count)
    (u : m ≤ t) (v : t < n) (h : κ₁.zone t i) : i ∈ L :=
  a.inside _ u v i ((g.zones t (v.trans_le e) i).mp h)

theorem Ended.fork (u : Ended κ₁ c m t θ) (g : Regraded κ κ₁ β π₀ Δ)
    (a : κ.Span m n L) (b : κ.Span n t J) (z : Disjoint L J)
    (r : m ≤ n) (s : n ≤ t) (e : t ≤ κ.count) :
    Ended κ₁ c m n θ ∧ Ended κ₁ c n t θ := by
  constructor
  · intro i h j l q y
    obtain ⟨ih,hi⟩ := mem_Ico.mp h
    by_cases h₁ : t ≤ j
    · exact u i (mem_Ico.mpr ⟨ih,hi.trans_le s⟩) j h₁ q y
    obtain ⟨x,x₀,_,_,x₁,_⟩ := q
    exact (Set.disjoint_left.mp z (translated g a (s.trans e) ih hi x₀)
      (translated g b e l (lt_of_not_ge h₁) x₁)).elim
  intro i h j l q y
  obtain ⟨ih,hi⟩ := mem_Ico.mp h
  exact u i (mem_Ico.mpr ⟨r.trans ih,hi⟩) j l q y

theorem no_skip (g : Regraded κ κ₁ β π₀ Δ) (a : κ.Span m t L)
    (k : κ.Known t L π p s l j v B)
    {i u : ℕ} (im : m ≤ i) (it : i < t) (tu : t ≤ u) (q : Edge κ₁ i u) :
    t = u := by
  obtain ⟨z,z₀,_,_,_,z₁⟩ := q
  have y := translated g a k.valid.le im it z₀
  exact le_antisymm tu (le_of_not_gt fun d => z₁ t it d
    ((g.zones t k.valid z).mpr ((k.area z).mpr y)))

theorem parent (g : Regraded κ κ₁ β π₀ Δ) (a : κ.Span m t L)
    (k : κ.Known t L π p s l j v B) (c : ℕ → Option ℤ) :
    Ended κ₁ c m t (c t) := by
  intro i h u r q y
  have d := mem_Ico.mp h
  rwa [no_skip g a k d.1 d.2 r q]

theorem top (g : Regraded κ κ₁ β π₀ Δ) (a : κ.Span m t L)
    (k : κ.Known t L π p s l j v B) (c : ℕ → Option ℤ) :
    Ended κ₁ c m (t+1) (lower (c t) (lengthAt κ₁ t)) := by
  intro i h u r q _
  obtain ⟨ih,hi⟩ := mem_Ico.mp h
  by_cases z : i = t
  · rw [z]
  have := no_skip g a k ih (show i < t by omega) (show t ≤ u by omega) q
  omega

end NR15.Tier.Track
