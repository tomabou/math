import NR53.TieLabLiftFamily
import NR53.TraceColor

/-! Restriction of a zero extension is the original alternating form. The larger coordinate set inherits all support conditions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop.Back
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)
variable {π' p' s' q' t' : J → ℤ} {f : J → F} {A' : Form F (J → F)}
  {c : ℕ} {P₂ : FamilyOut F J}

theorem same (e : J ↪ I) (A : Form F W) :
    (A.pull (take F e)).pull (incl F e) = A := by
  apply form_ext
  intro i j
  rw [at_entry]
  change A.val (take F e (axis F (e i))) (take F e (axis F (e j))) = _
  rw [take_axis,take_axis]

theorem in_range (d : (A'.pull (take F e)).val (axis F a) (axis F b) ≠ 0) :
    a ∈ Set.range e ∧ b ∈ Set.range e := by
  change A'.val (take F e (axis F a)) (take F e (axis F b)) ≠ 0 at d
  constructor
  · by_contra w
    rw [take_out w,map_zero] at d
    exact d rfl
  by_contra w
  rw [take_out w,map_zero] at d
  exact d rfl

theorem here (A : Form F W) (e : J ↪ I) (i j : J) :
    (A.pull (take F e)).val (axis F (e i)) (axis F (e j)) = A.val (axis F i) (axis F j) :=
  (at_entry e _ i j).symm.trans (by rw [same])

theorem law (e : J ↪ I) (h : Legal p' s' A') :
    Legal (price e p') (price e s') (A'.pull (take F e)) := by
  intro a b t
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := in_range t
  rw [here] at t
  simp only [price,on_image]
  exact h i j t

theorem localize (g : Frame e α α') (v : ∀ i ∉ α'.zone, A'.val (axis F i) = 0) :
    ∀ a ∉ α.zone, (A'.pull (take F e)).val (axis F a) = 0 := by
  intro a d
  apply row_zero
  intro b
  by_contra t
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := in_range t
  rw [here,v _ (g.mem.not.mpr d)] at t
  exact t rfl

theorem blank (g : Frame e α α') (v : Blank α' A') :
    Blank α (A'.pull (take F e)) := by
  intro a b h
  by_contra t
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := in_range t
  exact t ((here ..).trans (v i j (g.together.mpr h)))

/-! The embedding preserves a meet of admissible prices and the required hyperplane after each positive displacement. -/
theorem allow (e : J ↪ I) (u : Allowed p' s' j f) :
    Allowed (price e p') (price e s') (e j) (extend e f 0) := by
  intro i h
  by_cases d : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := d
    rw [on_image] at h
    simp only [price,on_image]
    exact u k h
  exact (h (outside _ _ _ d)).elim

theorem small (g : Frame e α α') (v : ∀ i ∉ α'.zone, f i = 0) :
    ∀ a ∉ α.zone, extend e f 0 a = 0 := by
  intro a h
  by_cases d : a ∈ Set.range e
  · obtain ⟨k,rfl⟩ := d
    rw [on_image,v _ (g.mem.not.mpr h)]
  exact outside _ _ _ d

theorem stretch_bound (e : J ↪ I) (v : ∀ i, f i ≠ 0 → p' i - p' j < 2*l) :
    ∀ a, extend e f 0 a ≠ 0 → price e p' a - price e p' (e j) < 2*l := by
  intro a t
  by_cases d : a ∈ Set.range e
  · obtain ⟨k,rfl⟩ := d
    rw [on_image] at t
    simp only [price,on_image]
    exact v k t
  exact (t (outside _ _ _ d)).elim

theorem installed_in (t : Projects e P₀ Q₀) (j : J) (p : J → ℤ) (A : Form F W)
    (f : J → F) :
    Projects e (installed P₀ (price e p) (A.pull (take F e)) (e j) (extend e f 0))
      (installed Q₀ p A j f) := by
  have q := t.next (price e p) (A.pull (take F e)) j (extend e f 0)
  rw [price,back,same,back] at q
  exact q

theorem raised (g : Frame e α α') (t : Projects e P₀ Q₀)
    (k : ∀ a, s a % 2 = 1) (law : Legal p s A) (allow : Allowed p s (e j) v)
    (u : Realizes p s P₀ (tightSet P₀))
    (d : 0 < l) (r : Realizes (stretch (p ∘ e) j l) (s ∘ e)
      (installed Q₀ (p ∘ e) (A.pull (incl F e)) j (v ∘ e)) (stars F j α'.zone)) :
    Realizes (stretch p (e j) l) s (installed P₀ p A (e j) v) (stars F (e j) α.zone) := by
  rw [← stretch_at] at r
  have z := give_realizes g j r
  refine installed_valid k law allow u ?_ d
  apply earlier_span k law allow d u _ z
  intro w x
  rw [give_raw (t.next p A j v),installed_raw w x]

/-! Record indices are translated by one offset. Every coefficient outside the local axes is exactly zero. -/
structure Inserted (e : J ↪ I) (κ : Archive F I) (φ : Archive F J) (c : ℕ) : Prop where
  size : c + φ.count ≤ κ.count
  area : ∀ o < φ.count, ∀ i, κ.zone (c+o) (e i) ↔ φ.zone o i
  internal : ∀ o < φ.count, ∀ a, κ.zone (c+o) a → a ∈ Set.range e
  time : ∀ o < φ.count, (κ.flags (c+o)).2.2.2.1 = (φ.flags o).2.2.2.1
  base : ∀ o < φ.count, (κ.flags (c+o)).2.2.1 = (φ.flags o).2.2.1
  pin : ∀ o < φ.count, ∀ j, (φ.flags o).1 = (φ.axes j).val →
    (κ.flags (c+o)).1 = (κ.axes (e j)).val
  row : ∀ o < φ.count, κ.col (c+o) = extend e (φ.col o) 0

theorem Inserted.known (d : Inserted e κ φ c) (g : Frame e α α')
    (t : φ.Known (o+α'.nodes) α'.zone π' p' s' l j f G) (B : D ≃ₗ[F] D) :
    κ.Known ((c+o)+α.nodes) α.zone (price e π') (price e p') (price e s') l
      (e j) (extend e f 0) B := by
  rw [Nat.add_assoc,← g.nodes]
  refine ⟨(Nat.add_lt_add_left t.valid c).trans_le d.size,?_,(d.time _ t.valid).trans t.time,
    ?_,d.pin _ t.valid j t.pin,?_⟩
  · intro a
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := d.internal _ t.valid _ h
      exact g.mem.mp ((t.area i).mp ((d.area _ t.valid i).mp h))
    intro h
    obtain ⟨i,rfl⟩ := support g h
    exact (d.area _ t.valid i).mpr ((t.area i).mpr (g.mem.mpr h))
  · rw [d.base _ t.valid,t.base,price,on_image]
  rw [d.row _ t.valid,t.row]

/-! A positive motion inside an embedded subtree is sound in the ambient space with the same free pivot and time. -/
theorem raised_here (g : Frame e α α') (t : Projects e P₀ Q₀)
    (k : ∀ j, s' j % 2 = 1) (l₀ : Legal p' s' A') (w : Allowed p' s' j f)
    (u : Realizes (price e p') (price e s') P₀ (tightSet P₀))
    (all : ∀ m : ℤ, 0 < m →
      Realizes (stretch p' j m) s' (installed Q₀ p' A' j f) (stars F j α'.zone)) :
    ∀ m : ℤ, 0 < m → Realizes (stretch (price e p') (e j) m) (price e s')
      (installed P₀ (price e p') (A'.pull (take F e)) (e j) (extend e f 0))
      (stars F (e j) α.zone) := by
  intro m d
  apply raised g t (odd e k) (law e l₀) (allow e w) u d
  simp only [price,back,same]
  exact all m d

theorem translated (g : Frame e α α') (a : Kept κ.Known r o α
    (price e π') (stretch (price e p') (e j) l) (price e s') P₀ B)
    (k : ∀ j, s' j % 2 = 1) :
    Kept κ.Known r o α (price e π') (price e (stretch p' j l)) (price e s') P₀ B := by
  refine .adjust a (odd e k) ?_
  intro i q
  obtain ⟨x,rfl⟩ := support g q
  refine ⟨rfl,?_,rfl⟩
  have v := congrFun (stretch_at e (price e p') j l) x
  rw [Function.comp_apply,price,back] at v
  simp only [price,on_image]
  exact v

/-! Extend a verified local archive by an offset, preserving its raw families, operator and complete recorded proof. -/
set_option maxHeartbeats 650000 in
theorem graft (d : Inserted e κ φ c)
    (b : Kept φ.Known r o α' π' p' s' Q₀ G)
    (k : ∀ i, s' i % 2 = 1) :
    ∃ α P₀ B, Frame e α α' ∧
      Kept κ.Known r (c+o) α (price e π') (price e p') (price e s') P₀ B ∧
      Projects e P₀ Q₀ ∧ Tracks e B G := by
  induction b with
  | void => exact ⟨_,_,_,.void,.void,Crop.base e,fun _ => rfl⟩
  | @pair o i j π p s n a b =>
    refine ⟨_,_,_,.pair j i,.pair (fun v => n (e.injective v)) ?_ (odd e b),?_,fun _ => rfl⟩
    · rintro _ (rfl|rfl)
      · simp only [price,on_image];exact a _ (.inl rfl)
      simp only [price,on_image];exact a _ (.inr rfl)
    have u := duo (F:=F) e (price e p) (price e s) j i
    simp only [price,back] at u
    exact u
  | @merge o α β _ _ _ _ _ _ _ _ _ y f g =>
    obtain ⟨_,_,_,v,h,q,t⟩ := f k
    obtain ⟨_,_,_,w,b,m,l⟩ := g k
    rw [v.nodes,← Nat.add_assoc] at b
    exact ⟨_,_,_,.merge v w,.merge h b (apart v w y),q.both m,t.chain l⟩
  | @raise o α π p s Q G l j f h A _ pos held a b off cross z bound all entry ih =>
    obtain ⟨γ,P,B,g,r,t,y⟩ := ih k
    have one : extend e f 0 (e j) = 1 := (on_image ..).trans h
    have v : Tracks e (liftAt (A.pull (take F e)) (e j) (extend e f 0) one)
        (liftAt A j f h) := by
      intro w
      have t₀ := Crop.step e (A.pull (take F e)) j (extend e f 0) w
      rw [same,back] at t₀
      exact t₀
    exact ⟨_,_,_,.raise l g,translated (.raise l g)
      (.raise (h:=one) r pos (g.mem.mp held) (allow e a) (law e b) (localize g off)
        (blank g cross) (small g z) (fun u => stretch_bound e (bound u))
        (raised_here g t k b a r.taped.built.good.sound all) (d.known g entry _)) k,
      installed_in t j p A f,y.chain v⟩
  | adjust _ odd₀ f g =>
    obtain ⟨_,_,_,h,b,t,y⟩ := g odd₀
    refine ⟨_,_,_,h,.adjust b (odd e odd₀) ?_,t,y⟩
    intro a v
    obtain ⟨i,rfl⟩ := support h v
    simp only [price,on_image]
    exact f _ (h.mem.mpr v)

/-! Entries of the primal operator and the produced alternating form can be read in the embedded coordinates. -/
theorem linear (u : Spin B) (a : B 1 = 1) (v : Spin G) (b : G 1 = 1)
    (t : Tracks e B G) (x : W) :
    mat B (incl F e x) = incl F e (mat G x) := by
  have z := t (gen F x)
  rw [push_gen,unit_gen u a,unit_gen v b,push_gen] at z
  simpa using congrArg (firstVec (F:=F) (I:=I)) z

theorem form_at (t : Tracks e B G) (i j : J) :
    (form B).val (axis F (e i)) (axis F (e j)) =
      (form G).val (axis F i) (axis F j) := by
  have h := t (basisElt F i * basisElt F j)
  rw [map_mul,into,into] at h
  have u := t 1
  rw [map_one] at u
  simp only [form_apply,basisElt] at h ⊢
  rw [h,u,vac_push,vac_push]

theorem mat_at (u : Spin B) (a : B 1 = 1) (v : Spin G) (b : G 1 = 1)
    (t : Tracks e B G) (i j : J) :
    mat B (axis F (e i)) (e j) = mat G (axis F i) j := by
  have w := linear u a v b t (axis F i)
  rw [incl_axis] at w
  rw [w]
  exact congrFun (take_incl e (mat G (axis F i))) j

/-! Only the consecutive segment of rows belonging to one child is needed to extract that child. -/
structure Clip (e : J ↪ I) (κ : Archive F I) (φ : Archive F J) (c : ℕ) : Prop where
  area : ∀ o < φ.count, ∀ i, φ.zone o i ↔ κ.zone (c+o) (e i)
  time : ∀ o < φ.count, (φ.flags o).2.2.2.1 = (κ.flags (c+o)).2.2.2.1
  base : ∀ o < φ.count, (φ.flags o).2.2.1 = (κ.flags (c+o)).2.2.1
  pin : ∀ o < φ.count, ∀ j, (κ.flags (c+o)).1 = (κ.axes (e j)).val →
    (φ.flags o).1 = (φ.axes j).val
  row : ∀ o < φ.count, ∀ i, φ.col o i = κ.col (c+o) (e i)

theorem Clip.known (d : Clip e κ φ c) (g : Frame e α α')
    (t : κ.Known (o+α.nodes) α.zone π p s l (e j) v B)
    (b : o = c+m) (r : m+α.nodes < φ.count) (G : E ≃ₗ[F] E) :
    φ.Known (m+α'.nodes) α'.zone (π ∘ e) (p ∘ e) (s ∘ e) l j (v ∘ e) G := by
  rw [b,Nat.add_assoc] at t
  rw [g.nodes]
  refine ⟨r,fun i => ?_,(d.time _ r).trans t.time,(d.base _ r).trans t.base,
    d.pin _ r _ t.pin,?_⟩
  · rw [d.area _ r,t.area,g.mem]
  funext i
  rw [d.row _ r,t.row]
  rfl

/-! Restrict the recorded operator to a single interval without scanning rows from a different component. -/
set_option maxHeartbeats 800000 in
theorem Clip.apply (d : Clip e κ φ c)
    (z₀ : Kept κ.Known r o α π p s P₀ B) (u : α.zone ⊆ Set.range e)
    (odd : ∀ i, s i % 2 = 1) (bc : o = c+m) (r₁ : m+α.nodes ≤ φ.count) :
    ∃ α' Q₀ G, Frame e α α' ∧
      Kept φ.Known r m α' (π ∘ e) (p ∘ e) (s ∘ e) Q₀ G ∧
      Projects e P₀ Q₀ ∧ Tracks e B G := by
  induction z₀ generalizing m with
  | void => exact ⟨_,_,_,.void,.void,Crop.base e,fun _ => rfl⟩
  | @pair o i j π p s n a b =>
    obtain ⟨k,rfl⟩ := u (show i ∈ (Structure.pair j i).zone from .inr rfl)
    obtain ⟨l,rfl⟩ := u (show j ∈ (Structure.pair j (e k)).zone from .inl rfl)
    refine ⟨_,_,_,.pair l k,.pair (fun v => n (congrArg e v)) ?_
      (fun _ => b _),duo e _ _ _ _,fun _ => rfl⟩
    rintro _ (rfl|rfl)
    · exact a _ (.inl rfl)
    exact a _ (.inr rfl)
  | @merge o α β _ _ _ _ _ _ _ _ _ y f g =>
    rw [Structure.nodes] at r₁
    obtain ⟨a,_,_,v,h,q,t⟩ := f (fun _ x => u (.inl x)) odd bc (by omega)
    obtain ⟨b,_,_,w,k,m,l⟩ := g (fun _ x => u (.inr x)) odd (m:=m+α.nodes) (by omega) (by omega)
    rw [← v.nodes] at k
    exact ⟨_,_,_,.merge v w,.merge h k (v.apart w y),q.both m,t.chain l⟩
  | @raise o α π p s P₀ B l a v h A _ pos held allow law off cross small bound all entry ih =>
    rw [Structure.nodes] at r₁
    have ed := bc
    obtain ⟨j,rfl⟩ := u held
    obtain ⟨γ,Q,G,y,k,b,t⟩ := ih u odd bc (by omega)
    rw [stretch_at]
    have z := travel e A j v h
    have g : Allowed (p ∘ e) (s ∘ e) j (v ∘ e) := fun _ m => allow _ m
    refine ⟨_,_,_,.raise l y,
      .raise k pos (y.mem.mpr held) g (legal e law) (y.off off) (y.blank cross)
        (fun _ n => small _ (y.mem.not.mp n)) (fun r _ q => bound r _ q) ?_
        (d.known y entry ed (by omega) _),b.next p A j v,t.chain z⟩
    intro m w
    rw [← y.zone]
    exact b.raise u odd law allow k.taped.built.good.sound w (all m w)
  | adjust _ o f g =>
    obtain ⟨α',Q,G,y,k,b,t⟩ := g u o bc r₁
    exact ⟨_,_,_,y,.adjust k (fun _ => o _) (fun i q => f _ (y.mem.mp q)),b,t⟩

/-! Charge data and signs outside an embedded forest may be assigned by the parent. -/
theorem restore (d : Inserted e κ φ c)
    (b : Kept φ.Known r 0 α' (π ∘ e) (p ∘ e) (s ∘ e) Q₀ G)
    (k : ∀ i, s i % 2 = 1) :
    ∃ α P₀ B, Frame e α α' ∧ Kept κ.Known r c α π p s P₀ B ∧
      Projects e P₀ Q₀ ∧ Tracks e B G := by
  have k' : ∀ i, (s ∘ e) i % 2 = 1 := fun _ => k _
  obtain ⟨α,P,B,g,h,y,t⟩ := graft d b k'
  refine ⟨α,P,B,g,.adjust h (odd e k') ?_,y,t⟩
  intro a x
  obtain ⟨j,rfl⟩ := support g x
  simp only [price,on_image,Function.comp_apply,true_and]

end NR53.Wedge.Spin.Crop.Back
