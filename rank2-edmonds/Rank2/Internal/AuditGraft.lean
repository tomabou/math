import Rank2.Internal.AuditFetch

/-! The rooted tree on an expanding side. On each insertion the
machine installs exactly one new parent and inserts the corresponding
mask bit. Both tables are read back for the continuation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dispatch
open Internal Internal.Cut Rank2.Forest

variable {m : ℕ} {D : Wire} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {p : Grow.Parent m} {X : Set (Fin m)} {u t : Fin m}

def peel (m : ℕ) (r : Code D (Cut.Mask m)) : Select D (Support m) :=
  Flow.collect fun i => Flow.branch (r.atIdx i) (.label true) (.label false)

theorem peel_ok {x : D K} {r : Code D (Cut.Mask m)}
    (hr : Cost g r x (included X) 0 0) :
    Selects g (peel m r) x (fun b => b = included X) (m*3) 0 := by
  have hs (i : Fin m) : Selects g
      (Flow.branch (r.atIdx i) (.label true) (.label false)) x
      (fun b => b = included X i) 3 0 := by
    apply Selects.branch (v := 0) (b := 0) (hr.get i).run
    cases included X i <;> exact Selects.label rfl
  have ha := Selects.collect (U := fun i j => j = included X i) (v := fun _ => 3) hs
  simpa [peel] using ha.change (Q := fun b => b = included X) (fun _ h => funext h)

def extend (D : Wire) (p : Grow.Parent m) (X : Set (Fin m)) (u t : Fin m) :
    Select D (Grow.Parent m × Support m) :=
  let update := Code.pair (.write (load D p) (.addr t) (.addr u))
    (.write (emit D X) (.addr t) (.flag true))
  Flow.aux update ((vector u (depth m) (.seq .snd .fst)).bind fun q =>
    (peel m (.seq .snd .snd)).bind fun b => .label (q,b))

theorem extend_ok (g : Gauge K) (x : D K) (p : Grow.Parent m) (X : Set (Fin m)) (u t : Fin m) :
    Selects g (extend D p X u t) x (fun z =>
      z = (Function.update p t u,included (insert t X))) (m*rate m) 0 := by
  have ha := Cost.addr g x t
  have hp := (load_ok g x p).set ha (Cost.addr g x u)
  have hx := (emit_ok g x X).set ha (Cost.flag g x true)
  rw [write_mask] at hx
  have hs := Peek.snd (A := D) (B := Both (Track m) (Cut.Mask m)) g x
    (Function.update p t u,included (insert t X))
  have hv := vector_ok u (depth_ok m).le (hs.left.cost (low_track g _))
  rw [Fintype.card_fin] at hv
  have hw := peel_ok (X := insert t X) (hs.right.cost (h := 0) (fun _ => trivial))
  have hc : Selects g
      ((vector u (depth m) ((Code.snd (A := D) (B := Both (Track m) (Cut.Mask m))).seq .fst)).bind
      fun q => (peel m (.seq .snd .snd)).bind fun b => .label (q,b))
      (x,Function.update p t u,included (insert t X))
      (fun z => z = (Function.update p t u,included (insert t X)))
      (m*(depth m*6)+m*3) 0 :=
    hv.bind fun _ hq => hw.map fun _ hb => Prod.ext hq hb
  refine (Selects.aux (hp.pair hx).run hc).weaken ?_ le_rfl
  unfold rate depth
  have : 0 < m := Nat.zero_lt_of_lt t.isLt
  nlinarith

end Rank2.Audit.Dispatch
namespace Rank2.Audit.Play
open Internal Internal.Cut Expose.Play Expose.Device
open Internal.Bridge (frames)

variable {m d i b : ℕ} {T : Set (Fin m)} {x u t : Fin m}
  {G : Roads m} {f : Gear d m (frames m)} {P : Claim m}

theorem graft {R : Span T} (s : Recorded R x) (hu : u ∈ T) (ht : t ∉ T)
    (hk : ∀ (R' : Span (insert t T)) (_ : Recorded R' x),
      (∀ ⦃i j⦄, (i,j) ∈ R'.arcs → Join R u t i j) → game f G i b P) :
    game f G i (m+b) P := by
  refine Dispatch.pay x (s := Dispatch.extend _ s.parent T u t)
    (S := fun z => z = (Function.update s.parent t u,included (insert t T))) ?_ ?_
  · intro K _ _ g a W _
    exact Dispatch.extend_ok g a s.parent T u t
  rintro ⟨q,z⟩ he
  obtain ⟨hq,hz⟩ := Prod.mk.inj he
  have hq' : Grow.Forest (Join s.valid.span u t) {x} (insert t T) q :=
    hq.symm ▸ s.valid.graft hu ht
  apply hk hq'.span (record hq')
  intro j k hj
  change Graph (Grow.links q) j k at hj
  rw [hq] at hj
  have h := s.valid.graft_edges hu ht hj
  change (j,k) ∈ Grow.links s.parent ∨ _ at h
  rw [←s.known] at h
  exact h

theorem init_pair (x y : Fin m) (hne : x ≠ y)
    (hk : ∀ (R : Span ({x,y} : Set (Fin m))) (_ : Recorded R x),
      (∀ ⦃i j⦄, (i,j) ∈ R.arcs → i = x ∧ j = y ∨ i = y ∧ j = x) → game f G i b P) :
    game f G i (m+b) P := by
  let a := Grow.Forest.start (fun _ _ => True) ({x} : Set (Fin m))
  have h : y ∉ ({x} : Set (Fin m)) := hne.symm
  apply graft (record a) (u := x) rfl h
  rw [Set.pair_comm] at hk
  intro R s hs
  apply hk R s
  intro i j he
  rcases hs he with h|h
  · change Graph (Grow.links id) i j at h
    simp [Grow.links_iff,Grow.arc_iff] at h
  exact h

end Rank2.Audit.Play
