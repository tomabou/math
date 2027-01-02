import NR15.Tier.GnTerminal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F] {h : Plan n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}
namespace Flow


set_option maxHeartbeats 1200000 in
theorem lift [NeZero n] (q : Flow h t α.full f σ P A₀)
    (start : Layout u 0 base)
    (b : Upper.Build r α ρ π f σ P A₀)
    (e : α.FitsLeaves π σ)
    (y : Matches u 0 α.zone π σ) (o : ∀ i, σ i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (allow : Allowed f σ a v) (legal : Legal f σ A)
    (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.full.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (range : r = true → ∀ i, v i ≠ 0 → f i - f a < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch f a m) σ (installed P f A a v) (stars F a α.zone))
    (entry : (orderTag n u.1.2).Known t α.zone π f σ l a v (A₀.trans (liftAt A a v hv)))
    (data : recall base.pin u.1.2 (color u) u.2.2.2.2 t α.zone A) :
    Flow h (t+1) (.stretchBy l α.full) (stretch f a l) σ
      (installed P f A a v) (A₀.trans (liftAt A a v hv)) := by
  have m : Fold u t α.zone a := ⟨held,entry.pin,entry.area⟩
  have g : Rising u t α.zone P a base.pin f σ v A l := by
    refine ⟨m,entry.valid,q.aligned,entry.time,entry.row,data,?_,?_,
      legal,off,allow,small,o,pos,all _ pos⟩
    · intro i d j z g
      exact q.stable _ d _ z (by rw [start.labels,start.labels,g])
    · exact fun _ d _ z eq => cross _ _ (q.together _ d _ z eq)
  have b₀ : Upper.Build r (.rise l α) ρ π (stretch f a l) σ
      (installed P f A a v) (A₀.trans (liftAt A a v hv)) :=
    .raise b pos held allow legal off small range all
  obtain ⟨part,Θ,d,c⟩ := q.packed.context
  have read := c.supply g b.good hv
  have service := clerk b₀ (fun _ v => (y _ v).1) (g.prices h) g.real
    (fun i z => by
      obtain rfl := Option.some.inj z
      refine ⟨Nat.lt_succ_self t,?_⟩
      ext k
      exact in_field.trans (m.area k)) read
  obtain ⟨w,s⟩ := m.layout h c.layout c.whole (q.tiny b e held g.real) (b.other e held)
  exact ⟨Packed.single s (m.area_next h c.layout c.whole) held service (physical_rise (p:=f) b A hv),
    g.prices h,q.closed,fun _ d _ z _ => (m.hit h d).trans (m.hit h z).symm,
    fun _ d _ z _ => ⟨d,z⟩⟩

end Flow
end NR53.Recovery.Mid.Fir

