import NR15.Tier.OkReply
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open Recovery.Book Recovery.Book.Double
open Packing.Routes
open Substitute Substitute.Pool

variable {q : Schedule n u k} {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector}

variable {L D : Set (Fin n)} {Q R : Tagged F (Fin n) (Fin n)}
  {Θ : Fin n → Tagged F (Fin n) (Fin n)} {d : Option (Fin u.1.2.1)}
  {d₀ : Fin n → Option (Fin u.1.2.1)} {part : Rescan.Period.Partition n}
  {m : ℕ} {B : Recovery.Book F}

variable {C : Mem Card} {p₀ : Mem Pointer} {b₀ : Mem F}
  {l₀ : ℤ} {v : Fin n → F}


namespace Schedule

def guard (q : Schedule n u k) (w : Fin u.1.2.1) : Set (Fin n) :=
  {i | ∃ x : Fin u.1.2.1, w.val = x.val+1 ∧ q.band x = q.band w ∧
    q.base x ≠ x ∧ i ∈ field n u x}

theorem unguarded (e : q.base w = w) : q.guard w = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro i ⟨x,r,d,_,_⟩
  have l : q.base w ≤ x := by
    unfold base
    rw [←d]
    exact q.left _
  omega

theorem previous_mask (e : w.val = x.val+1) (v : q.band x = q.band w) :
    q.guard w = if q.base x = x then ∅ else (field n u x : Set (Fin n)) := by
  ext i
  constructor
  · rintro ⟨y,d,_,f,h⟩
    have z : y = x := Fin.ext (by omega)
    subst y
    rw [ite_eq_right f]
    exact h
  intro h
  split at h
  · exact False.elim h
  exact ⟨x,e,v,by assumption,h⟩
end Schedule

namespace Port
variable (c : Port q β Y w.val part L P A₀ Θ d₀)
include c

theorem neighbor (m : Fold u w.val L a)
    {j : part.Tops} (d : j ∈ part.active L)
    (z : d₀ j.val = some x) (v : q.band x = q.band w) :
    w.val = x.val+1 ∧ j.val = a ∧ (field n u x : Set (Fin n)) = cell u w.val j.val := by
  obtain ⟨t,b⟩ := (c.clerk j d).past _ z
  obtain ⟨i,h,r⟩ := q.pivot_in x
  have y : i = a := Fin.ext (r.symm.trans ((q.held _ _ v).trans m.pin))
  subst i
  have ne : q.base w ≠ w := by
    have d : q.base w ≤ x := by unfold Schedule.base;rw [←v];exact q.left _
    omega
  obtain ⟨p,e,k⟩ := q.predecessor ne
  obtain ⟨s,_,g,_⟩ := c.previous m e k
  have u₀ : a ∈ cell u w.val j.val := by rw [←b];exact h
  have m₀ : j.val = a := Fin.ext
    ((show mark u w.val a = j.val.val from u₀).symm.trans
      ((c.layout.labels a).trans (congrArg Fin.val s)))
  rw [m₀,g] at z
  obtain rfl := Option.some.inj z
  exact ⟨e,m₀,b⟩

theorem layer (g : Rising u w.val L P a root f σ v A l₀)
    {j : part.Tops} (p : j.val = a)
    (d : (field n u x : Set (Fin n)) = cell u w.val j.val)
    (v₀ : q.band x = q.band w)
    {y : Mem F} (z : ∀ i ∈ field n u x, atN n y i = 0) :
    ColumnLayer (ports part f A) (part.active L) j (voice u)
      (atPrice f a v) (atN n y) := by
  have r : {i | (ports part f A).ofAxis i = j} = (field n u x : Set (Fin n)) :=
    (c.layout.strand _).trans d.symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i _
    unfold voice signs
    split <;> simp
  · intro i h e
    have b : i ∈ field n u w :=
      in_field.mpr ((g.fold.area i).mpr ((c.layout.inside c.whole i).mp h))
    have l : color u i ≠ true := by
      intro t
      apply e
      change i ∈ {i | (ports part f A).ofAxis i = j}
      rw [r]
      exact q.previous_black v₀ b t
    rw [voice,signs,ite_eq_right l]
  · intro i _ j _ e
    by_contra y
    have b := recorded g.legal g.off (fun _ y => (g.aligned _ y).2) i j y
    unfold voice signs at e
    rw [b] at e
    cases d : color u i <;> simp [d] at e
  · intro i _ d
    by_contra y
    exact d (congrArg (fun v => if v = true then (1:ℤ) else -1)
      ((Context.col_color g.fold g.aligned g.allow g.small i y).trans
        (congrArg (color u) p.symm)))
  intro i b
  exact z i (show i ∈ (field n u x : Set (Fin n)) by rw [←r];exact b)

end Port
end Fast
end NR53.Recovery.Mid.Fir
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open Recovery.Book Recovery.Book.Double
open Packing.Routes
open Substitute Substitute.Pool

variable {q : Schedule n u k} {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector}

variable {L D : Set (Fin n)} {Q R : Tagged F (Fin n) (Fin n)}
  {Θ : Fin n → Tagged F (Fin n) (Fin n)} {d : Option (Fin u.1.2.1)}
  {d₀ : Fin n → Option (Fin u.1.2.1)} {part : Rescan.Period.Partition n}
  {m : ℕ} {B : Recovery.Book F}

variable {C : Mem Card} {p₀ : Mem Pointer} {b₀ : Mem F}
  {l₀ : ℤ} {v : Fin n → F}

namespace Port
variable (c : Port q β Y w.val part L P A₀ Θ d₀)
include c

theorem asks (g : Rising u w.val L P a root f σ v A l₀)
    (s : Snapshot q w C p₀ b₀) (e : Set.EqOn β B (occupied w.val))
    {y : Mem F} (z : ∀ i ∈ q.guard w, atN n y i = 0)
    {T : Finset part.Free}
    (t : Wedge.confined (ports part f A) (part.active L) T)
    (h : ((ports part f A).inputRow (atPrice f a v)).success (atN n y) T) :
    let R := ports part f A
    ∀ i ∈ T, Double.AtTip (Θ (R.tag i).val) (R.hub (R.tag i))
      {j | R.ofAxis j = R.tag i} (payline u w.val) (voice u)
      (p₀ (R.hub (R.tag i)).val)
      (((q.references w part d₀) (R.tag i)).map (q.side w).atNode)
      (q.side w).m B (voice u (R.tip i)) := by
  let R := ports part f A
  intro R' i m
  let j : part.Tops := R.tag i
  have a₀ : j ∈ part.active L := t _ m
  have a₁ : {j | R'.ofAxis j = R'.tag i} = cell u w.val j.val := c.layout.strand _
  rw [a₁]
  have r : ((q.references w part d₀) (R.tag i)).map (q.side w).atNode =
      q.ref w (d₀ j.val) := by
    change ((d₀ j.val).map (fun x => some (q.link w x))).map (q.side w).atNode =
      (d₀ j.val).map (fun x => q.follows w x)
    cases d₀ j.val <;> rfl
  rw [show ((q.references w part d₀) (R'.tag i)).map (q.side w).atNode = _ from r]
  apply (c.strong j a₀).supplied s e
  intro x d v u₀
  obtain ⟨r₀,p,k⟩ := c.neighbor g.fold a₀ d v
  have zero : ∀ l ∈ field n u x, atN n y l = 0 :=
    fun l b => z l ⟨x,r₀,v,u₀,b⟩
  exact (c.layer g p k v zero).row t h ⟨i,m⟩ rfl

set_option maxHeartbeats 1100000 in
theorem outlet [NeZero n]
    (g : Rising u w.val L P a root f σ v A l₀)
    (b : ValidAt L P f σ) (hv : v a = 1) (saved : Saved q β Y) :
    Outlet (physical L (A₀.trans (liftAt A a v hv)) (installed P f A a v))
      a L (q.guard w) (payline u (w.val+1)) (voice u)
      (q.side w) β (occupied (w.val+1)) (pageAddress w) := by
  intro z mass size active ptr eq cost side test zero
  obtain ⟨C,l,r,data,read⟩ := record_ready saved eq ptr
  rw [g.fold.pin] at read
  have lim : n ≤ (q.side w).N := by rw [Schedule.side,q.width]; omega
  have old := earlier Matches.all (g.prices q.h) test
  have v₀ : Query (payline u w.val) (voice u) a
      {i | (ports part f A).ofAxis i ∈ part.active L} (cost+l₀) side
      (atN n (Book.route z).2) := by
    rw [c.layout.support c.whole]
    exact current g.aligned old
  have success := c.toContext.search g.aligned g.odd b g.pos g.allow g.legal g.real old
  have p := Packing.Scan.serve_selected (z:=v) (A:=A) (c.approved g data) read
    mass lim size active v₀ success
    (fun _ t h => c.asks g data (prior_page eq ptr) zero t h)
  exact p.mono (fun _ y => c.toContext.shot hv y)

end Port
end Fast
end NR53.Recovery.Mid.Fir
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open Recovery.Book Recovery.Book.Double
open Packing.Routes
open Substitute Substitute.Pool

variable {q : Schedule n u k} {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector}

variable {L D : Set (Fin n)} {Q R : Tagged F (Fin n) (Fin n)}
  {Θ : Fin n → Tagged F (Fin n) (Fin n)} {d : Option (Fin u.1.2.1)}
  {d₀ : Fin n → Option (Fin u.1.2.1)} {part : Rescan.Period.Partition n}
  {m : ℕ} {B : Recovery.Book F}

variable {C : Mem Card} {p₀ : Mem Pointer} {b₀ : Mem F}
  {l₀ : ℤ} {v : Fin n → F}

namespace Port
variable (c : Port q β Y w.val part L P A₀ Θ d₀)
include c

theorem move_shot (hv : v a = 1) {J : Finset (Fin n)} {z b : Fin n → F} {d : F}
    (p : Shot (onSet (ports part f A) (part.active L) (atPrice f a v) a v A
      (fun i : part.Tops => Θ i.val) J) a z d b) :
    Shot (physical L (A₀.trans (liftAt A a v hv)) (installed P f A a v) J) a z d b := by
  have tie : matrixForm (stage part f A).form = exactForm f A := rfl
  rw [installed_onSet (R:=ports part f A) (f:=v) (j:=a)
    (d₀:=atPrice f a v) f tie rfl] at p
  obtain ⟨⟨w,d,y,s,u,e⟩,o,l⟩ := p
  obtain ⟨z,t,b,rfl,j⟩ := e
  obtain ⟨h,X,g⟩ := c.glued.sound b
  refine ⟨⟨w,d,_,s,u,⟨z,t,h,rfl,j⟩,X,g.nodup,g.inside,g.labels,g.central,?_⟩,o,l⟩
  rw [g.equation]
  rfl

set_option maxHeartbeats 900000 in
theorem extend (g : Rising u w.val L P a root f σ v A l₀)
    (hv : v a = 1) (e : w.val = x.val+1) (r : q.band x = q.band w) :
    Extends a (Θ a) (physical L (A₀.trans (liftAt A a v hv)) (installed P f A a v))
      (payline u (x.val+1)) (payline u (w.val+1)) (cell u w.val a) L := by
  obtain ⟨u₀,h,_,b⟩ := c.previous g.fold e r
  have sub : cell u w.val a ⊆ L := by
    rw [←b]
    exact fun _ d => (g.fold.area _).mp (in_field.mp
      (q.sub (le_of_lt (show x < w from by omega)) r d))
  have fixed : mark u w.val a = a.val := (c.layout.labels a).trans (congrArg Fin.val u₀)
  have eq : ∀ i ∈ cell u w.val a, (stage part f A).B i a = 0 := by
    intro i b
    change tightMatrix f A i a = 0
    have y := g.cross i (sub b) a g.fold.live ((show mark u w.val i = a.val from b).trans fixed.symm)
    simp [tightMatrix,y]
  refine ⟨sub,⟨-l₀,?_⟩,?_⟩
  · intro i v m
    rw [←e,((g.prices q.h) _ (sub v)).1,(g.aligned _ (sub v)).1,stretch,
      ite_eq_right m.symm,sub_eq_add_neg]
  intro J z d b t y
  apply c.move_shot hv
  obtain ⟨w₀,b₀,x₀,r₀,p,u₁⟩ := t.has
  have l : Use (fun i : part.Tops => Θ i.val) (part.active L) J w₀ b₀ x₀ (r₀ • blade a d b) := by
    have k : Θ (part.name a).val J w₀ b₀ x₀ (r₀ • blade a d b) := by rw [u₀];exact u₁
    simpa using Use.take (Q:=fun i : part.Tops => Θ i.val) (S:=part.active L)
      (k:=part.name a) h k (.empty _)
  have s : blade a d b ∈ Submodule.span F (stars F a (cell u w.val a)) :=
    Submodule.add_mem _ (Submodule.smul_mem _ d (Submodule.subset_span (.inl rfl)))
      (in_stars a (cell u w.val a) b y)
  have p₀ : atPrice f a v a = 1 := by simp [atPrice,hv]
  refine ⟨⟨w₀,b₀,_,r₀,p,_,_,l,rfl,?_⟩,t.clear,t.unit⟩
  rw [map_smul,preserve_star p₀ eq s]

end Port
end Fast
end NR53.Recovery.Mid.Fir
end
