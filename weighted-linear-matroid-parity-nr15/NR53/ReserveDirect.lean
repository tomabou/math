import NR53.ReserveEntryQuery

/-! The direct pass covers all old active, stationary, and light-child tests from the existing prefix. It never fabricates an earlier parent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}
variable {s₀ s₁' s₂' : Shelf} {f₂ : ℕ → Bool} {t₂ : Bool}
variable {sₐ s_b : Sides} {cₐ c_b : Bool}
variable {y₀ y₁ y₂ : Foyer F}

def Accessible (D : Family F (Fin n) U) (w : Queue F) (c : Config F)
    (b : Mem Bool) (v : Desk F H (Fin n)) :=
  ∀ a : Fin n, indirect c b a.val ≠ true →
    Covers D (localQueue w c b a.val).1.2 v.L a (axis F a)

structure Direct (R : Hubs D H) (A : Set (Fin n)) (P : Fin n → Prop) (v : Desk F H (Fin n))
    (r : Mem ℕ) (d : Ids) (u : Inbox) (f : Mem Bool) : Prop where
  verified : Verified R A P v u
  here : ∀ a ∈ A, ¬P a → occurs d a.val → f a.val ≠ true → Knows R r u v a
  size : u.1.1 ≤ d.1

theorem direct_info (h : Implements R w₀.1.1 p₀.1.2.2.2 v)
    (g : Eligible A P p₀) (l : Accessible D w₀ p₀.1 Y₀ v) (r : Mem ℕ) (d : Ids) :
    Direct R A P v r d (directPass w₀ p₀ r Y₀ d) (indirect p₀.1 Y₀) := by
  have t (i : ℕ) : Implements R (localQueue w₀ p₀.1 Y₀ i).1.1 p₀.1.2.2.2 v := by
    rw [local_data];exact h
  obtain ⟨e,k⟩ := delivered r silent d (entryAt w₀ p₀ Y₀)
  refine ⟨Verified.nil.receives e ?_,?_,by simpa [directPass,silent,nil] using k⟩
  · rintro _ ⟨i,_,rfl⟩ p
    unfold entryAt at p ⊢
    split at p
    next u =>
      rw [ite_eq_left u]
      obtain ⟨y,z⟩ := (Bool.and_eq_true _ _).mp u
      obtain ⟨a,m,n,rfl⟩ := (g _).mp y
      obtain ⟨q,b⟩ := (t a.val).awaken (w₀:=localQueue w₀ p₀.1 Y₀ a.val)
        (l a (by simp_all)) p
      exact ⟨a,m,n,((t a.val).writes.data.hub a).symm,rfl,q,b.issued,b.hit⟩
    exact (p rfl).elim
  intro a m n u f y j z x a₀
  have b := l a f
  let w' := localQueue w₀ p₀.1 Y₀ a.val
  have q := ((t a.val).awake_iff (w₀:=w') b).mpr ⟨y,j,z,x,a₀⟩
  obtain ⟨r₀,p⟩ := (t a.val).awaken (w₀:=w') b q
  have a₁ : sends d (entryAt w₀ p₀ Y₀) (heardEvent w' p₀.1.2.2.2 a.val) :=
    ⟨_,u,by simp [entryAt,g.yes m n,f,w']⟩
  have v₀ : Known R r (directPass w₀ p₀ r Y₀ d) a (listen w' p₀.1.2.2.2 a.val) := by
    have y' := e.has a₁ q
    simp only [heardEvent,room,w',local_data,h.writes.data.hub] at y'
    exact y'
  exact v₀.early q (p.min _ _ x a₀)

/-! A higher-priority contact in the first pass suppresses the transfer of an old pin at the same address. -/
section
variable {rₐ r_b r_c : Mem ℕ} {bₐ : Mem Bool}

def blocks (r : Mem ℕ) (p : Pin) (i : ℕ) :=
  !(decide (p.2 = 0)) && decide (r i < r p.1)

def Hidden (R : Hubs D H) (r : Mem ℕ) (u : Inbox) (a : Fin n) :=
  blocks r (u.2 (addr R (R.ofAxis a))) a.val = true

theorem hidden_iff :
    Hidden R r u₀ a ↔ (u₀.2 (addr R (R.ofAxis a))).2 ≠ 0 ∧
      r a.val < r (u₀.2 (addr R (R.ofAxis a))).1 := by simp [Hidden,blocks]

theorem Known.hide (q : Known R r u₀ b t) (p : t ≠ 0)
    (g : R.ofAxis a = R.ofAxis b) (e : r a.val < r b.val) :
    Hidden R r u₀ a := by
  rw [hidden_iff,g]
  exact ⟨q.2.nonzero p,e.trans_le (q.rank p)⟩

theorem Hidden.up (q : Hidden R r u₀ b)
    (g : R.ofAxis a = R.ofAxis b) (e : r a.val ≤ r b.val) :
    Hidden R r u₀ a := by
  rw [hidden_iff,g]
  obtain ⟨h,t⟩ := hidden_iff.mp q
  exact ⟨h,e.trans_lt t⟩

theorem Hidden.knows (q : Hidden R r u₀ a)
    (h : ∀ j, (u₀.2 j).2 ≠ 0 → occurs u₀.1 j) (t : ℕ) :
    Known R r u₀ a t := by
  obtain ⟨m,n⟩ := hidden_iff.mp q
  exact ⟨h _ m,.inr ⟨m,.inl n⟩⟩

theorem Known.over (q : Known R r u₀ b t) (g : R.ofAxis a = R.ofAxis b)
    (l : t ≠ 0) (y : r a.val < r b.val) (s : ℕ) :
    Known R r u₀ a s := by
  refine ⟨by rw [g];exact q.1,?_⟩
  rw [g]
  exact q.2.trans (.inr ⟨l,.inl y⟩)

theorem queued_slots (r : Mem ℕ) (d : Ids) (f : ℕ → Reserve.Event) (j : ℕ)
    (h : ((deliver r silent d f).2 j).2 ≠ 0) :
    occurs (deliver r silent d f).1 j := by
  have m := (delivered r silent d f).1
  rcases m.picked j with e|e
  · rw [e] at h;exact (h rfl).elim
  exact (m.slots j).mpr (.inr ⟨_,e,h⟩)

/-! Second pass through a rank. Previous parent identifiers are translated into positions of the current prefix. The new offer is suppressed when a strictly higher direct hit exists. -/
def relayAt (w : Queue F) (p : Policy F) (r : Mem ℕ) (b : Mem Bool) (old name : Mem ℕ)
    (u : Inbox) (i : ℕ) : Reserve.Event :=
  let j := room w.1.1 i
  (j,i,if allowed p i && indirect p.1 b i && !(blocks r (u.2 j) i)
    then name (old i) else 0)

def notifyRank (w : Queue F) (p : Policy F) (r : Mem ℕ) (b : Mem Bool)
    (old name : Mem ℕ) (d : Ids) :=
  let u := directPass w p r b d
  deliver r u d (relayAt w p r b old name u)

def Nominee (A : Set (Fin n)) (P : Fin n → Prop) (d : Ids) (f : Mem Bool) (a : Fin n) :=
  a ∈ A ∧ ¬P a ∧ occurs d a.val ∧ f a.val = true

structure SummaryOK (R : Hubs D H) (A : Set (Fin n)) (P : Fin n → Prop)
    (v : Desk F H (Fin n)) (r : Mem ℕ) (u : Inbox) (d : Ids) (f : Mem Bool)
    (time : Mem ℕ) : Prop where
  valid : ∀ a, Nominee A P d f a → ¬Hidden R r u a → time a.val ≠ 0 →
    ∃ z, First D v.L v.order a (time a.val) z
  maximum : ∀ a, Nominee A P d f a → ¬Hidden R r u a →
    ¬(v.M (R.ofAxis a)).live → Heard D v.L v.order a →
    ∃ b, Nominee A P d f b ∧ R.ofAxis a = R.ofAxis b ∧
      (a = b ∨ r a.val < r b.val) ∧ time b.val ≠ 0

theorem notify_length (w : Queue F) (p : Policy F) (r : Mem ℕ) (b : Mem Bool)
    (old name : Mem ℕ) (d : Ids) :
    (notifyRank w p r b old name d).1.1 ≤ 2*d.1 := by
  have l : (directPass w p r b d).1.1 ≤ d.1 := by
    simpa [directPass,silent,nil] using (delivered r silent d (entryAt w p b)).2
  exact (delivered r (directPass w p r b d) d (relayAt w p r b old name
    (directPass w p r b d))).2.trans ((Nat.add_le_add_right l _).trans_eq (two_mul _).symm)

theorem relay_value (h : Implements R w₀.1.1 k v) (e : Eligible A P p₀)
    (l : Nominee A P d (indirect p₀.1 Y₀) a) (f : ¬Hidden R r u₀ a)
    (old name : Mem ℕ) :
    relayAt w₀ p₀ r Y₀ old name u₀ a.val =
      (addr R (R.ofAxis a),a.val,name (old a.val)) := by
  unfold Hidden addr at f
  simp [relayAt,room,addr,h.writes.data.hub,e.yes l.1 l.2.1,l.2.2.2,f]

/-! Combining the two passes gives verified and complete notifications. Only a maximum with its earliest parent is needed per new component. -/
section
variable (hₐ : Implements R w₀.1.1 k v) (gₐ : Eligible A P p₀)
  (s₄ : SummaryOK R A P v r u₀ d (indirect p₀.1 Y₀) (r_b ∘ rₐ))

include hₐ gₐ s₄

theorem relay_sound (e : sends d (relayAt w₀ p₀ r Y₀ rₐ r_b u₀) e₀)
    (f : e₀.2.2 ≠ 0) : Identifies R A P v e₀ := by
  obtain ⟨j,p,rfl⟩ := e
  simp only [relayAt,Bool.and_eq_true] at f
  split at f
  next e =>
    obtain ⟨⟨y,m⟩,t⟩ := e
    obtain ⟨a,l,g,rfl⟩ := (gₐ _).mp y
    have u : Nominee A P d (indirect p₀.1 Y₀) a := ⟨l,g,p,m⟩
    have z : ¬Hidden R r u₀ a := by
      simp only [room,hₐ.writes.data.hub] at t
      simpa [Hidden,addr] using t
    obtain ⟨v,q⟩ := s₄.valid _ u z f
    rw [relay_value hₐ gₐ u z]
    exact ⟨a,l,g,rfl,rfl,v,q.issued,q.hit⟩
  exact (f rfl).elim

theorem relay_knows (m : Mail r u₀ u₁ (sends d (relayAt w₀ p₀ r Y₀ rₐ r_b u₀)))
    (o : ∀ j, (u₀.2 j).2 ≠ 0 → occurs u₀.1 j)
    (l : Nominee A P d (indirect p₀.1 Y₀) a) : Knows R r u₁ v a := by
  intro z t y q b
  by_cases j : Hidden R r u₀ a
  · exact (j.knows o t).more m
  obtain ⟨i,e,v₀,h,n₀⟩ := s₄.maximum _ l j z ⟨t,y,q,b⟩
  have g : ¬Hidden R r u₀ i :=
    fun b => j (b.up v₀ (h.elim (fun k => k ▸ le_rfl) le_of_lt))
  have u := m.has (e₀:=(addr R (R.ofAxis i),i.val,r_b (rₐ i.val)))
    ⟨_,e.2.2.1,relay_value hₐ gₐ e g _ _⟩ n₀
  have f : Known R r u₁ i (r_b (rₐ i.val)) := u
  rcases h with rfl|h
  · obtain ⟨y₀,x⟩ := s₄.valid _ e g n₀
    exact f.early n₀ (x.min _ _ q b)
  exact f.over v₀ n₀ h _

omit s₄ in
theorem rank_saved (f : Direct R A P v r d (directPass w₀ p₀ r Y₀ d) (indirect p₀.1 Y₀))
    (s : SummaryOK R A P v r (directPass w₀ p₀ r Y₀ d) d (indirect p₀.1 Y₀) (r_b ∘ rₐ))
    (e : Enlarges B A d) (z : v.Done R B) :
    Verified R A P v (notifyRank w₀ p₀ r Y₀ rₐ r_b d) ∧
    CompleteAt R A P r v (notifyRank w₀ p₀ r Y₀ rₐ r_b d) := by
  have t := (delivered r (directPass w₀ p₀ r Y₀ d) d
    (relayAt w₀ p₀ r Y₀ rₐ r_b (directPass w₀ p₀ r Y₀ d))).1
  refine ⟨f.verified.receives t (fun _ => relay_sound hₐ gₐ s),?_⟩
  intro i g p
  rcases (e i).mp g with b|b
  · exact fun j _ _ y l => False.elim (z.2 i b j ⟨_,_,y,l⟩)
  by_cases h : indirect p₀.1 Y₀ i.val = true
  · exact relay_knows hₐ gₐ s t (queued_slots r d (entryAt w₀ p₀ Y₀)) ⟨g,p,b,h⟩
  exact (f.here i g p b h).more t

end

end

end NR53.Reserve
