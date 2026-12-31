import Rank2.Internal.PermitAsk
import Rank2.Internal.PermitExclude
import Rank2.ExpandPass.Pair

/-! Charge the exclusion code along the actual search paths, for
both coordinates of one group. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round
open Run History Internal Forest
variable {m k d : ℕ} {S : Area m} {E : Finset (Line m)} {B₀ : Rates}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {z : Fin d → K} {B : Mid m K} {D₂ : EntryTable m 2 K} {l : Log m K}
  {a₀ : Gear d m k} {ρ : Rates} {Y : Lens.Banks m K}
  {V : Line m → Line m → K}

theorem paid_mask_eq (s : Layout m (k^2)) (C : Route m) (e : Line m)
    (f : Square.Routine d (k^2) 1) (p : Lens.Exclude m) :
    Lens.askPaid s (Lens.Mask.bits s C e) f p = Lens.askPaid s (Lens.rule C e) f p := by
  unfold Lens.askPaid Lens.inspect Lens.measure;rw [Lens.Mask.read_eq]

def question (a : Gear d m k) (C : Route m) (i : Fin m) (S : Area m)
    (b : Bool) (p : Layout m (k^2) → Lens.Exclude m) :
    Watch (State d m) (Option (Fin 2 × Line m)) :=
  both fun α => withRule (k^2) S C (i,α) fun s θ =>
    focus (.pair (readSeed d m) (.pair (weights d m) (half d m b)))
      (Lens.askPaid s θ a.read (p s))

theorem question_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (i : Fin m) (hS : S.card ≤ k^2) (b : Bool)
    (hy : Lens.Indexed g ρ.t B V (readBank b Y)) (E : Finset (Line m))
    {p : Layout m (k^2) → Lens.Exclude m}
    (hp : ∀ s, s.area = S → ∀ e, Tests g (p s e) l.flat.wt (e ∈ E) (Lens.limitW (k^2)) ρ.t)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (question a₀ l.flat.toRoute i S b p) (state z B D₂ l R Y)
      (Lens.tells (W:=State d m)
        (Any (fun α => Lens.Success B (l.flat.axis (i,α)) S V E))
        (state z B D₂ l R Y) (2*price m k ρ E.card)) ρ.peak := by
  obtain ⟨P,hr,ht⟩ := hc.read
  have hf : Meets ((Code.pair (readSeed d m) (.pair (weights d m) (half d m b))).run (height g)
      (state z B D₂ l R Y)) ((z,B,l.flat.wt),l.flat.wt,readBank b Y) 0 0 := by
    cases b <;> exact ⟨rfl,le_rfl,le_rfl⟩
  apply both_ok _ (price_nn hc _)
  intro α
  have hq := Lens.askPaid_ok hr (pad (k^2) S) (Lens.rule l.flat.toRoute (i,α))
    hs.two hs.alphabet hs.core hs.wt ht hy (hp _ (area_pad hS))
  rw [Lens.rule_eq,area_pad hS,Nat.cast_add] at hq
  apply withRule_ok hS
  rw [paid_mask_eq]
  apply ((focus_ok hf hq).weaken hc.scan).change
  rintro j y c ⟨hy,hi,hu⟩
  exact ⟨hy,hi,by unfold price; linarith only [hu]⟩

end Rank2.Local.Round
