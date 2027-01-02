import NR15.Tier.PaKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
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
variable [DecidableEq F] {h : Kit n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}
namespace River


theorem terminal (h : Kit n u) (q : Layout u t part) (start : Layout u 0 base)
    (b : Upper.Build r α ρ π f σ (leaf F f σ a α.zone) (LinearEquiv.refl _ _))
    (m : Away u 0 t α.zone) (e : a ∈ α.zone) (s : base.area a = α.zone)
    (z : ∀ i ∈ α.zone, ∀ j ∈ α.zone, α.full.together i j)
    (y : Matches u 0 α.zone π σ) (v : ∀ i ∈ α.zone, π i = f i)
    (o : ∀ i, σ i % 2 = 1) :
    River h t α.full f σ (leaf F f σ a α.zone) (LinearEquiv.refl _ _) := by
  have w : cell u 0 a = α.zone := (start.zone _).trans s
  have u₀ : Matches u 0 α.zone f σ :=
    fun i g => ⟨(y i g).1.trans (v i g),(y i g).2⟩
  have y₀ := u₀.after m h.graph.h
  have p := clerk (d:=none) b (fun i g => (y i g).1) y₀ (leaf_exposed o)
    (fun _ g => by cases g) (Flow.bare h.graph.h m e)
  have s₀ := (m.steady h.graph.h e w.subset).trans w
  refine ⟨Parcel.single q s₀ e (Strong.bare m e p) (physical_all b),y₀,?_,?_,fun i l j g _ => z i l j g⟩
  · intro i b j l
    change j ∈ α.zone
    have g : i ∈ cell u 0 a := w.symm ▸ (show i ∈ α.zone from b)
    rw [←w]
    exact l.symm.trans g
  · intro i l j g t
    rw [(m.keep h.graph.h l).1,(m.keep h.graph.h g).1]
    exact t

theorem tiny (q : River h t α.full f σ P A₀)
    (b : Upper.Build r α ρ π f σ P A₀)
    (e : α.FitsLeaves π σ) (z : a ∈ α.zone)
    (r₀ : Realizes (stretch f a l) σ (installed P f A a v) (stars F a α.zone)) :
    binary (color u) α.zone := by
  intro w
  have p (i) (g : i ∈ α.zone) : σ i = -1 := by
    rw [←(q.aligned _ g).2,voice,signs,ite_eq_right (by rw [w _ g];decide)]
  obtain ⟨k,d,y⟩ := b.other e z
  exact ⟨k,a,fun _ v => only_pair ((b.ordinary e p).column_node p z r₀) d z y v⟩

set_option maxHeartbeats 1200000 in
theorem lift [NeZero n] (q : River h t α.full f σ P A₀)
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
    River h (t+1) (.stretchBy l α.full) (stretch f a l) σ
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
  have read := c.toContext.supply g b.good hv
  have service := clerk b₀ (fun _ v => (y _ v).1) (g.prices h.graph.h) g.real
    (fun i z => by
      obtain rfl := Option.some.inj z
      refine ⟨Nat.lt_succ_self t,?_⟩
      ext k
      exact in_field.trans (m.area k)) read
  obtain ⟨w,s⟩ := m.layout h.graph.h c.layout c.whole (q.tiny b e held g.real) (b.other e held)
  exact ⟨Parcel.single s (m.area_next h.graph.h c.layout c.whole) held (Port.capture (w:=⟨t,entry.valid⟩) c g b.good hv h.saved service) (physical_rise (p:=f) b A hv),
    g.prices h.graph.h,q.closed,fun _ d _ z _ => (m.hit h.graph.h d).trans (m.hit h.graph.h z).symm,
    fun _ d _ z _ => ⟨d,z⟩⟩


section
variable {a₀ b₀ : Structure (Fin n)}

theorem real_area (h : Refill.localName base.pin a b) :
    base.area a = ({a,b} : Set (Fin n)) := by
  ext k
  refine ⟨fun r => h.2.2 _ r,?_⟩
  rintro (rfl|rfl)
  · exact h.1
  · exact h.2.1

theorem restrict {σ' : Fin n → ℤ} (q : Matches u t L f σ)
    (e : ∀ i ∈ L, π i = f i ∧ σ' i = σ i) : Matches u t L π σ' :=
  fun i a => ⟨(q i a).1.trans (e i a).1.symm,(q i a).2.trans (e i a).2.symm⟩


set_option maxHeartbeats 1600000 in
theorem real [NeZero n] (h : Kit n u) (start : Layout u 0 base)
    (e : Spin.Routed (orderTag n u.1.2)
      (recall base.pin u.1.2 (color u) u.2.2.2.2) r t a₀ π f σ P A₀)
    (labels : a₀.Pairs (Refill.localName base.pin)) (fit : a₀.EvenFees π)
    (q : Layout u t part) (m : Away u 0 t a₀.zone)
    (y : Matches u 0 a₀.zone π σ) (o : ∀ i, σ i % 2 = 1) :
    River h (t+a₀.nodes) a₀ f σ P A₀ := by
  induction e generalizing part with
  | void => exact River.void q h
  | @pair t i j π f σ ne v odd =>
    have b : Upper.Build (F:=F) r (.real (.pair j i)) id π f σ
        (leaf F f σ j {j,i}) (LinearEquiv.refl _ _) := .real (.pair ne v odd)
    exact terminal h q start b m (by exact Or.inl rfl) (real_area labels)
      (fun _ p _ d => ⟨p,d⟩) y v odd
  | @merge t α β π f σ P R A B a b z ih jh =>
    have l := ih labels.1 fit.1 q (m.shrink Set.subset_union_left)
      (y.restrict Set.subset_union_left) o
    obtain ⟨w,s⟩ := l.packed.layout
    have k := jh labels.2 fit.2 s ((m.shrink Set.subset_union_right).trans
      (Away.of_span (Nat.le_add_right _ _) a.kept.taped.span z))
      (y.restrict Set.subset_union_right) o
    rw [Structure.nodes,←Nat.add_assoc]
    exact l.merge k (Away.of_span (Nat.le_add_right _ _) b.kept.taped.span z.symm) z
      a.kept.taped.built.confined b.kept.taped.built.confined
  | @raise t α π f σ P B l j v hv A a pos held allow legal off cross small range all entry data ih =>
    have b : Upper.Build r (.real α) id π f σ P B := .real a.kept.taped.built
    have e := ih labels fit q m y o
    rw [Structure.nodes,←Nat.add_assoc]
    exact River.lift e start b fit y o pos held allow legal off cross small range all entry data
  | adjust _ z g ih =>
    have b := ih labels (Structure.EvenFees.congr fit (fun _ v => (g _ v).1.symm))
      q m (restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2⟩)) z
    exact b.adjust (fun _ d => (g _ d).2)


end
theorem cut_area {α₀ : Structure (Fin n)} {b₀ : ℤ} (l : Refill.Labels base.pin ρ (.cut b₀ α₀))
    (d : a ∈ α₀.zone) (e : ρ a = a) : base.area a = α₀.zone := by
  obtain ⟨g,u⟩ := l _ d
  rw [g,e] at u
  exact Set.ext fun i => (u i).symm

set_option maxHeartbeats 1600000 in
theorem upper [NeZero n] (h : Kit n u) (start : Layout u 0 base)
    (e : Upper.Routed (orderTag n u.1.2)
      (recall base.pin u.1.2 (color u) u.2.2.2.2) r t α ρ π f σ P A₀)
    (labels : Refill.Labels base.pin ρ α) (fit : α.FitsLeaves π σ)
    (q : Layout u t part) (m : Away u 0 t α.zone)
    (y : Matches u 0 α.zone π σ) (o : ∀ i, σ i % 2 = 1) :
    River h (t+α.nodes) α.full f σ P A₀ := by
  induction e generalizing part with
  | real a => exact River.real h start a labels fit q m y o
  | @cut t α ρ π f σ l j pos pin names v odd =>
    have b : Upper.Build (F:=F) r (.cut l α) ρ π f σ
        (leaf F f σ j α.zone) (LinearEquiv.refl _ _) := .cut pos pin names v odd
    exact terminal h q start b m pin (cut_area (α₀:=α) (b₀:=l) labels pin (names _ pin))
      (fun _ p _ d => ⟨p,d⟩) y v odd
  | @merge t α β ρ π f σ P R A B a b z ih jh =>
    have l := ih labels.1 fit.1 q (m.shrink Set.subset_union_left)
      (y.restrict Set.subset_union_left) o
    obtain ⟨w,s⟩ := l.packed.layout
    have k := jh labels.2 fit.2 s ((m.shrink Set.subset_union_right).trans
      (Away.of_span (Nat.le_add_right _ _) a.kept.taped.span z))
      (y.restrict Set.subset_union_right) o
    rw [Upper.nodes,←Nat.add_assoc]
    exact l.merge k (Away.of_span (Nat.le_add_right _ _) b.kept.taped.span z.symm) z
      a.kept.taped.built.confined b.kept.taped.built.confined
  | @raise t α ρ π f σ P B l j v hv A a pos held allow legal off cross small range all entry data ih =>
    have e := ih labels fit q m y o
    rw [Upper.nodes,←Nat.add_assoc]
    exact River.lift e start a.kept.taped.built fit y o pos held allow legal off cross small range
      all entry data
  | adjust _ z g ih =>
    have b := ih (labels.congr (fun _ y => (g _ y).2.2.2.symm))
      (fit.congr (fun _ v => ⟨(g _ v).1.symm,(g _ v).2.2.1.symm⟩)) q m
      (restrict y (fun _ d => ⟨(g _ d).1,(g _ d).2.2.1⟩)) z
    exact b.adjust (fun _ d => ⟨(g _ d).2.1,(g _ d).2.2.1⟩)


end River
end NR53.Recovery.Mid.Fir.Fast
