import FastLDMI.Tier.Component

/-! # Restoring the ordinary semantics of the unchanged store -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

variable {u : Store V K} {c : V → Twig V K}


variable {X R J₀ : Matrix V V K}

variable {Z : Matrix V V K}

omit [Fintype V] [DecidableEq V] in
theorem Atom.z (a : Atom P Y C M Z L) (s : Span C e) :
    (zBlock M).submatrix e e = L.submatrix e e := by
  rw [← z_sub,a.coord s,(screen_projects _ _).block]

omit [DecidableEq V] in
theorem Atom.read (a : Atom P Y C M Z L) (r : C i) (s : C j) : zBlock M i j = L i j := by
  classical
  exact congrFun (congrFun (a.z (Span.subtype C)) ⟨i,r⟩) ⟨j,s⟩

omit [Fintype V] [DecidableEq V] in
theorem Component.physical (m : Component C M X) (a : Atom P Y C M Z L)
    (s : Span C e) (u : IsUnit (L.submatrix e e).det) :
    X.submatrix e e = Z.submatrix e e := by
  have y := (m s).symm.trans (a.coord s)
  rw [a.z s,screen,screen] at y
  have d := congrArg (fun T => (basis (L.submatrix e e))⁻¹ * T) y
  simp only [← Matrix.mul_assoc,nonsing_inv_mul _ (basis_iso u).unit,Matrix.one_mul] at d
  ext i j
  exact neg_injective (show -(X.submatrix e e) i j = -(Z.submatrix e e) i j from
    congrFun (congrFun d (inr i)) (inl j))

omit [Fintype V] in
theorem restore_layer (w : Sheet P C x M) (m : Readout C x M X)
    (r : ∀ i, C i → Arbor.Face (P.plain X) (region C x.m (x.m i)) (x.m i)
      x.q (zBlock M)) : Surface (P.plain X) C x (zBlock M) :=
  ⟨w.fixed,r,fun i j v z => w.block (inl i) (inl j) v z,w.price,fun s => m.contact w s⟩

omit [Fintype V] in
theorem Branch.readout (w : Branch P C h q M l f x A) (m : Component C M X) :
    Readout C x A X := by
  intro U _ _ e s
  obtain ⟨k,d⟩ := s.fill h w.center
  exact (w.coordinates m s d).2

omit [Fintype V] in
theorem Branch.real (w : Branch P C h q M l f x A) (m : Component C M X)
    (z : ∀ i, C i → P.offset i = 0) (a : Surface (P.plain X) C x (zBlock A)) :
    Arbor.Branch (P.plain X) C h q (zBlock M) l f x (zBlock A) := by
  refine ⟨a,w.positive,w.center,w.split,w.ordinary,w.parity,w.ready,w.prices,
    fun s _ b => (w.coordinates m s b).1,?_,?_⟩
  · intro U _ _ e s
    rw [← m.tile z s]
    exact w.base s
  intro U _ _ e s k d
  rw [← m.tile z s]
  exact w.top s k d

theorem Stored.real (w : Stored P Y C h q M t) (v : EmptyOn Y C)
    (m : Component C M X) (a : Alt X) :
    Arbor.Real (P.plain X) C h q (zBlock M) t := by
  induction w with
  | point g y => exact .point ⟨y.singleton,y.fixed,(g.read y.member y.member).trans y.read⟩
  | pair g y =>
    refine .pair ⟨y.two,y.ne,y.returnTo,y.parity,y.amount,
      fun i j p t => (g.read p t).trans (y.read _ _ p t),?_,?_,y.price⟩
    · intro U _ _ e s
      rw [g.z s]
      exact y.unit s
    intro U _ _ e s
    simp only [Book.plain,g.z s,m.physical g s (y.unit s)]
    exact y.contact s
  | fork d k ih =>
    have u : Readout _ _ _ X := d.readout m
    have s := fun i p => ih i p (fun j e => v _ e.1) (u.component d.low p)
    have y := restore_layer d.low u (fun i p => (s i p).face a)
    have z := (Stored.fork d k).unspent v
    exact .fork (d.real m z y) s
  | held d _ => have e := d.owner _ d.center; rw [v _ d.center] at e; contradiction

theorem Cache.restore (w : Cache P Y C u M) (v : EmptyOn Y C)
    (m : Readout C u.toBed M X) (a : Alt X) :
    Forest (P.plain X) C u (zBlock M) := by
  have t := fun i p => (w.stored i p).real (fun _ k => v _ k.1) (m.component w.toSheet p) a
  exact ⟨restore_layer w.toSheet m (fun i p => (t i p).face a),t⟩

end
end FastLDMI.Tier
