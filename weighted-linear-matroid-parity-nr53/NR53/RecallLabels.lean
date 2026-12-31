import NR53.RecallMinimum
import NR53.DelayedChosen
import NR53.DelayedCrossing

/-! The inverse time directory recovers the original earliest hit in constant time from the group header. A post is named by its unchanged axis index. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Recall
open Finset Matrix Skew Skew.Hubs Skew.Hubs.Delayed Skew.Hubs.Guide Classical
variable {F X : Type} [Field F] [DecidableEq F] {J : Type*} {T : J → ℝ}
  {n m k i j s t l : ℕ}
variable {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {g : Guide E} {M : Table F H (Fin n)} {L : Posted F (Fin n)}
  {σ : Fin n → ℕ} {a b c : Fin n} {v : Delayed.Desk F H (Fin n)}
  {z : Office F} {u w : Label}

def mainLabel (n t : ℕ) (back : Mem ℕ) :=
  if t = 1 then origin else slot ((n+1)*t+n) (back t-1)

def Primary (D : Family F (Fin n) U) (L : Posted F (Fin n))
    (σ : Fin n → ℕ) (a : Fin n) (u : Label) :=
  (D.c a ≠ 0 ∧ u = origin) ∨
  ∃ b, L.used b ∧ (D.B *ᵥ L.v b) a ≠ 0 ∧ u = slot (prior σ n b) b.val

theorem primary_label (p : Written R z.1 v.L v.order v.next)
    {f : Fin n → F} (d : First D v.L v.order a t f) :
    let u := mainLabel n t z.1.2.1
    Primary D v.L v.order a u ∧ 0 < u.1 ∧
    u.1 ≤ 2*((n+1)*t+n)+2 ∧ ∀ y, Primary D v.L v.order a y → u.1 ≤ y.1 := by
  obtain ⟨q,h,r⟩ := d
  rcases q with ⟨rfl,rfl⟩|⟨b,e,rfl,rfl⟩
  · refine ⟨.inl ⟨h,by simp [mainLabel]⟩,by simp [mainLabel,origin],?_,?_⟩
    · simp [mainLabel,origin]
    · rintro _ (⟨_,rfl⟩|⟨b,_,_,rfl⟩) <;> simp [mainLabel,origin,slot]
  have d₀ := p.order _ e
  have y : mainLabel n (v.order b) z.1.2.1 = slot (prior v.order n b) b.val := by
    simp [mainLabel,d₀.ne',p.back _ e,prior]
  dsimp only
  rw [y]
  refine ⟨.inr ⟨b,e,h,rfl⟩,by simp [slot],le_rfl,?_⟩
  rintro _ (⟨l,rfl⟩|⟨c,w,u,rfl⟩)
  · exact (d₀.not_ge (r _ _ (.inl ⟨rfl,rfl⟩) l)).elim
  have d := r _ _ (.inr ⟨c,w,rfl,rfl⟩) u
  simp only [slot,prior]
  gcongr

theorem MinOf.primary (p : Implements R z k v) (s : Closed E v.M v.L v.order)
    (e : g.velocity a = 1) (l : (v.M (R.ofAxis a)).live) (d : Chosen g v.M a) :
    MinOf (Primary D v.L v.order a)
      (mainLabel n (v.M (R.ofAxis a)).time z.1.2.1) := by
  obtain ⟨h,q,_,r⟩ := primary_label (z:=z) (v:=v) p.writes (s.chosen_first g e l d)
  exact .inr ⟨h,q,r⟩

/-! Recover the same first contact using original posts and insertions. A label at a primary time cannot coincide with an insertion label. -/
section

def tag (g : Guide E) (L : Posted F (Fin n)) (σ : Fin n → ℕ) (b : Fin n) :=
  slot (g.layout L σ n Fin.val b) b.val
def Extras (g : Guide E) (L : Posted F (Fin n)) (σ : Fin n → ℕ) (a : Fin n) (u : Label) :=
  ∃ b, Extra g L a b ∧ u = tag g L σ b
def Hits (g : Guide E) (L : Posted F (Fin n)) (σ : Fin n → ℕ) (a : Fin n) (u : Label) :=
  (D.c a ≠ 0 ∧ u = origin) ∨ ∃ b, Strikes g a b ∧ u = tag g L σ b
def Combined (g : Guide E) (L : Posted F (Fin n)) (σ : Fin n → ℕ) (a : Fin n) (u : Label) :=
  Primary D L σ a u ∨ Extras g L σ a u

variable (s₀ : Closed E M L σ) (h : Guide E)
include s₀ h

theorem to_hits (p : Combined h L σ a u) : ∃ y, Hits h L σ a y ∧ y.1 ≤ u.1 := by
  rcases p with (d|⟨b,e,r,rfl⟩)|⟨b,e,rfl⟩
  · exact ⟨u,.inl d,le_rfl⟩
  · obtain ⟨l,b,c,d⟩ := s₀.persists h Fin.isLt e r
    exact ⟨_,.inr ⟨l,⟨b,d⟩,rfl⟩,by simp only [tag,slot];gcongr⟩
  exact ⟨_,.inr ⟨b,⟨e.1.1,e.2⟩,rfl⟩,le_rfl⟩

theorem from_hits (p : Hits h L σ a u) : ∃ y, Combined h L σ a y ∧ y.1 ≤ u.1 := by
  rcases p with d|⟨b,e,rfl⟩
  · exact ⟨u,.inl (.inl d),le_rfl⟩
  by_cases f : b ∈ h.needed L
  · exact ⟨_,.inr ⟨b,⟨f,e.2⟩,rfl⟩,le_rfl⟩
  by_cases q : Delayed.Raw D L a b
  · have x : b ∈ primary L := q.1
    exact ⟨_,.inl (.inr ⟨b,q.1,q.2,rfl⟩),
      by rw [tag,Guide.layout,Guide.revised,ite_eq_right f,ite_eq_left x]⟩
  obtain ⟨l,r,y⟩ := s₀.by_auxiliary h Fin.isLt e f q
  exact ⟨_,.inr ⟨l,r,rfl⟩,by simp only [tag,slot];omega⟩

theorem tagged_primary (e : h.active b) (r : L.used c)
    (d : (tag h L σ b).1 = (slot (prior σ n c) c.val).1) : b = c := by
  have a : h.layout L σ n Fin.val b = prior σ n c := by simp [tag,slot] at d;exact d
  unfold Guide.layout Guide.revised at a
  split at a
  · exact (h.added_ne Fin.isLt a).elim
  next x =>
    have y := (h.normalized_all s₀.sealed e).resolve_right x
    rw [ite_eq_left y] at a
    exact s₀.unique y r (by simpa [prior] using a)

theorem tag_eq (p : Combined h L σ a u) (q : Hits h L σ a w) (e : w.1 = u.1) :
    w = u := by
  rcases q with ⟨_,rfl⟩|⟨b,d,rfl⟩ <;>
    rcases p with (⟨_,rfl⟩|⟨c,r,_,rfl⟩)|⟨c,r,rfl⟩
  · rfl
  · simp [origin,slot] at e
  · simp [tag,origin,slot] at e
  · simp [tag,origin,slot] at e
  · exact Prod.ext e (congrArg (fun i : Fin n => i.val+2) (tagged_primary s₀ h d.1 r e))
  · have f : h.layout L σ n Fin.val b = h.layout L σ n Fin.val c :=
      by simpa [tag,slot] using e
    rw [h.layout_inj Fin.isLt Fin.val_injective s₀.unique
      (h.normalized_all s₀.sealed d.1) (.inr r.1) f]

end

end NR53.Reserve.Recall
