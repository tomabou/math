import Rank2.Forest.Berth

/-! Initial and epoch-closing reconstruction on fully available
terminal rows. This version does not require an incoming pivot set. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Rebuild
open Fast Run Polynomial Circuit Internal Code
open scoped Classical

variable {m p d w h c t : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {g : Gauge K} {x : A K} {T : Task A d m p}
    {C : Mid m K} {R : EntryTable m p K} {v v₀ : Probe p K}
    {a : Fin m → K} {z : Fin d → K} {pay : ℕ → ℕ}
    {G : Kit d m} {P Q : ℕ[X]} {Y : Memory m p} {J : Journal Y}
    {r : Bank A (Line m) (Fin p)}

def empty (m p : ℕ) : Pointers (m := m) (fun _ => false) p :=
  ⟨fun _ h => (Bool.false_ne_true h).elim⟩

def full (G : Kit d m) (J : Journal Y) (T : Task A d m p) (r : Bank A (Line m) (Fin p)) :
    Flow A (fun _ : Berth m p => Expansion.Columns m p) :=
  (shape G J T (empty m p) id r).retain.bind fun H =>
    (Draft.hear H ((T.pull .fst).switch .snd) id (Bank.pull .fst r)
      (fun _ => Code.get (.seq .snd .snd)) (T.depot.pull .fst)).bind fun j =>
        .send (land H j) .snd

def Closed (J : Journal Y) (g : Gauge K) (c : ℕ) (C : Mid m K) (R : EntryTable m p K)
    (t w : ℕ) (pay : ℕ → ℕ) (B : Berth m p) (y : Expansion.Columns m p K) (f : ℕ) :=
  B.Paid J g c C R y ∧ ∃ u, Draft.Charged m p p w pay (drop Y B.state) u ∧
    f ≤ shapeW J p w t pay + u

omit [DecidableEq K] in
theorem complete_panel (R : EntryTable m p K) :
    Panel (fun _ => false) R (map (id : Fin p → Fin p)) := by
  rintro i _ ⟨j,k,hk⟩
  exact ⟨j,(schedule (id : Fin p → Fin p)).symm k,by simpa [map] using hk⟩

theorem Shaped.full {H : Draft.Shape J} {u : Expansion.Columns m p K}
    (hu : Shaped g c C R H u) (ht : Open T g x c w h pay z a C R v v₀) :
    Draft.Suitable H.draft g h
      (fun _ => Code.get (.seq .snd .snd)) (A := Both A (Expansion.Columns m p)) (x,u) R id := by
  intro i _
  have hh : Meets ((Code.seq .snd .snd : Code (Both A (Expansion.Columns m p)) _).run
      (height g) (x,u)) (R*Matrix.of u.1) 0 0 := by
    have he := congrArg Prod.snd hu.column.1
    exact ⟨he,le_rfl,le_rfl⟩
  exact ⟨_,Delivers.read (hh.weaken le_rfl (Nat.zero_le _)) (ht.images _ hu.column.2),
    fun j hj => hu.ready.correct.live j (H.draft.legal.graph.partition.inside _ _ hj),
    RankPanel.full _ _ _⟩

theorem closed (hg : Valid G t P Q) (ht : Open T g x c w h pay z a C R v v₀)
    (hy : Y.Compatible C R v) (hv : Small g (Y.allowance c) v)
    (hj : J.Valid C R v v₀) (hr : Delivers g r x R 4 h) :
    Flows g (full G J T r) x (Closed J g c C R t w pay)
      (max (shapeH P Q m p c h) (Draft.peak h)) := by
  have he : (empty m p).Valid R := fun _ he => (Bool.false_ne_true he).elim
  have hi : Inside (fun _ => false) Y.forest.active := fun _ he => (Bool.false_ne_true he).elim
  have ha := shaped (r := r) hg ht hy hv hj Function.injective_id (complete_panel R) he hi hr
  have hw := ha.retain
  rw [Fintype.card_fin] at hw
  refine Flows.bind hw ?_
  rintro H ⟨x',y⟩ f ⟨⟨hx,hu⟩,hf⟩
  change x' = x at hx
  subst x'
  have h₁ : Meets ((Code.fst (A := A) (B := Expansion.Columns m p)).run
      (height g) (x,y)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd (A := A) (B := Expansion.Columns m p)).run
      (height g) (x,y)) y 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ := (ht.pull h₁).switched h₂ hu.column
  have h₄ := Draft.heard hu.ready h₃ (hr.before (B := Expansion.Columns m p) y)
    (hu.full ht) (ht.depot.before (D := Expansion.Columns m p) y)
  rw [Fintype.card_fin] at h₄
  refine h₄.bind_same ?_
  rintro j u k ⟨hs,he,hk⟩
  subst u
  exact Flows.send (h₂.weaken le_rfl (Nat.zero_le _)) ⟨hu.paid hj hs,k,hk,
    by rw [add_zero];exact Nat.add_le_add_right hf _⟩

end Rank2.Forest.Rebuild
