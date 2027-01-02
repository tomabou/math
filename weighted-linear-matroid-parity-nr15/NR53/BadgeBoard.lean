import NR53.BadgeValue
import NR53.ThinRestore
import NR53.UseBudget
import NR53.FuseNode

/-! At the time of a stop a block either has a live record or has just exposed the records immediately below it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
section
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Recover Reprice Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
  {K L : Type} [DecidableEq L] {τ : Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}
variable {α : Fin n → L → Prop} {X : Set (Fin n)} {q : Tagged F (Fin n) L}
variable {v v' : Inventory F L n}

def Border (α : Fin n → L → Prop) (v : Inventory F L n)
    (s p : Fin n → ℤ) (h : Fin n → Pile F) (j : Fin n) (X : Set (Fin n)) (o : Prop) :=
  (o → ∃ q d G, Unseals s p h j X (forget q) d ∧ Contents α v s j X q d G) ∧
  (¬o → ∃ q, Badge α v s p h j X q)

theorem Badge.shorten (b : Badge α v s p h j X q) (f : Flexible s v)
    (t : ℕ) (odd : ∀ i, s i % 2 = 1) (lim : 0 < (h j).1 → t ≤ (h j).1)
    (e : ∀ i ∈ X, r i = stretch p j (-(t:ℤ)) i)
    (y : ∀ i ∈ X, h' i = Pile.resize (h i) ((h i).1-t)) :
    Border α v s r h' j X (endsAt (h j) t) := by
  have u (i) (g : i ∈ X) : (h i).2 = (h' i).2 := by rw [y i g];rfl
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨q,b.unseal h e u⟩
  intro w
  refine ⟨q,b.slide f odd e (fun i a => Or.inl (u i a)) ?_ ?_⟩
  · intro i a l; simp [y i a,Pile.resize,l]
  · intro i a l
    have d := b.shelf.size i a
    rw [y i a]
    unfold Pile.resize
    unfold endsAt at w
    simp only
    omega

theorem Border.same {o : Prop} (b : ¬o) (q : ∃ q, Badge α v s p h j X q) :
    Border α v s p h j X o := ⟨fun z => (b z).elim,fun _ => q⟩

/-! An actual pop has the children of the saved plate even when the proof supplying the unlabelled semantics used a different plate. Only recorded addresses are compared. -/
section
variable (z : Peel R s p h P o)
  (f₀ : Flexible s v) (o₀ : ∀ i, s i % 2 = 1)

include f₀ o₀

theorem Border.returned (k : z.Tops)
    (t : Border α v s p h (R.hub (z.boss k)) {i | R.ofAxis i = z.boss k} (o (z.boss k))) :
    ∃ q, Badge α v s p z.pile k.val {i | z.hubs.ofAxis i = k} q := by
  let a := z.boss k
  let V := {i | R.ofAxis i = a}
  have u (i) (e : z.hubs.ofAxis i = k) : i ∈ V :=
    (z.belongs i).symm.trans (congrArg z.boss e)
  by_cases l : o a
  · obtain ⟨q,d,G,w,c⟩ := t.1 l
    have g := ((z.valid a).popped l).points
    have same (i) (m : i ∈ V) : d.pin i = z.pin i := by
      rw [Peel.pin,show R.ofAxis i = a from m]
      exact Fin.ext ((w.points.head i m).symm.trans (g.head i m))
    have j : k.val ∈ centers d.pin V :=
      ⟨rfl,(same k.val rfl).trans k.property⟩
    have e : {i | z.hubs.ofAxis i = k} = d.cell k.val := by
      ext i
      constructor
      · intro b
        exact (same i (u i b)).trans (congrArg Subtype.val b)
      · intro b
        exact Subtype.ext ((same i (w.info.subset _ j b)).symm.trans b)
    rw [e]
    have r (i) (b : i ∈ d.cell k.val) : R.ofAxis i = a := w.info.subset _ j b
    refine ⟨G k.val,(c.lower _ j).move f₀ o₀ (fun i v => w.price i (r i v)) ?_⟩
    intro i v
    rw [Peel.pile,r i v,ite_eq_left l]
    exact w.points.from_old i (r i v)
  · obtain ⟨q,b⟩ := t.2 l
    have e : {i | z.hubs.ofAxis i = k} = V := by
      ext i
      refine ⟨u i,fun t => ?_⟩
      have w := (Released.kept z (i:=i) (by rwa [show R.ofAxis i = a from t])).1
      have y := (Released.kept z (i:=k.val) l).1
      exact Subtype.ext (w.trans ((congrArg R.hub t).trans (y.symm.trans k.property)))
    have m : R.hub (z.boss k) = k.val := (Released.kept z (i:=k.val) l).1.symm.trans k.property
    rw [e]
    rw [m] at b
    exact ⟨q,b.move f₀ o₀ (fun _ _ => rfl)
      (fun i t => (Released.kept z (by rwa [show R.ofAxis i = a from t])).2.2)⟩

end

end

/-! Handle a preferred pin reused without a push, and the two passive directions, by transporting the same stored ID witness. -/
section
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Recover Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {K L : Type} [DecidableEq L] {τ : Reprice.Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}
variable {α : Fin n → L → Prop} {X : Set (Fin n)} {q : Tagged F (Fin n) L}
variable {v v' : Inventory F L n}
variable [Fintype U] {E : R.Resolution} {t : ℕ}
namespace Badge
variable (g : Guide E) (b : g.Heads) (l : Alt B)
  (m : Loaded R s p h (fun i => forget (Q i))) (odd : ∀ i, s i % 2 = 1)
  (u : Wedge.Compatible p s (matrixForm l) (matrixForm D.form))
  (d : ∃ z : ℤ × ℤ, ∀ i, D.c i ≠ 0 → (p i,s i) = z)
  (y : E.full (R.ofAxis b.val)) (cl : NoInside R B)

section

include odd
theorem rest (x : Front.Data F) (f : Flexible s v)
    (z : ¬(g.stage.level b.val = 2 ∧ ¬Save.Fused g b))
    (old : Badge α v s p h (R.hub (R.ofAxis b.val)) {i | R.ofAxis i = R.ofAxis b.val} q)
    (limit : g.stage.level b.val = 1 → 0 < (h b.val).1 → t ≤ (h b.val).1) :
    Border α v s (g.advance p t) (Save.record g x h t) b.val {i | g.toHead i = b}
      (Save.expires g b h t) := by
  have o : Wedge.home R b.val = b.val := (Recording.steady g b z _).mpr (g.held _)
  have m : {i | g.toHead i = b} = {i | R.ofAxis i = R.ofAxis b.val} := by
    ext i
    change g.toHead i = b ↔ R.ofAxis i = R.ofAxis b.val
    rw [← home_iff,o,Recording.steady g b z]
  have w : R.hub (R.ofAxis b.val) = b.val := o
  rw [w,← m] at old
  by_cases a : g.stage.level b.val = 2
  · have l : Save.Fused g b := by_contra (fun h => z ⟨a,h⟩)
    have b' (i) (e : g.toHead i = b) :
        Save.record g x h t i = Pile.resize (h i) (longer (h i).1 t) := by
      rw [Save.record,e,ite_eq_left l]
    apply Border.same (fun e => by have := e.1;omega)
    refine ⟨q,old.slide f odd (t:=t) (fun i y => (g.growing b ((g.hot _).mp a) p t i y).symm)
      (fun i v => Or.inl (by rw [b' i v];rfl)) ?_ ?_⟩
    · intro i v l; simp [b' i v,Pile.resize,longer,l]
    · intro i v l; simp only [b' i v,Pile.resize,longer,ite_eq_right l.ne'];omega
  have q' (i) (e : g.toHead i = b) : Save.record g x h t i =
      if g.stage.level b.val = 1 then Pile.resize (h i) ((h i).1-t) else h i := by
    rw [Save.record,e,ite_eq_right (fun f => a f.1),Save.update,Save.stage_at g b i e,ite_eq_right a]
  by_cases e : g.stage.level b.val = 1
  · rw [Save.expires,and_iff_right e]
    refine old.shorten f t odd (limit e) ?_ (fun i r => by rw [q' i r,ite_eq_left e])
    intro i r
    have y := Save.stage_at g b i r
    have e' : g.stage.pin i = b.val := congrArg Subtype.val (show g.toHead i = b from r)
    rw [Guide.advance,g.speed,y,e,e',stretch]
    by_cases r : b.val = i <;> simp [r]
  have k : g.stage.level b.val = 0 := by have := g.stage.max b.val;omega
  refine Border.same (fun h => e h.1) ⟨q,old.move f odd ?_ ?_⟩
  · intro i r;simp [Guide.advance,g.speed,Save.stage_at g b i r,k]
  · intro i r;rw [q' i r,ite_eq_right e];exact Pile.Same.refl _

end

/-! The ID union used by the executable recovery step has a genuine preimage through the exact plate saved by the stack update. -/
section
local notation "Z" => (fun i => forget (Q i))

section

include y in
theorem born :
    forget (g.stated l Q b) = g.born b l Z := by
  rw [Guide.stated,ite_eq_left y,forget_mount];rfl

include y in
theorem unit : g.stated l Q b ∅ 0 0 1 1 := by
  rw [Guide.stated,ite_eq_left y]
  refine ⟨1,1,Use.empty _,?_,branch_one _ _ _⟩
  simp [Form.one]

include y m odd in
theorem exposure :
    Takes (Use (fun i => Q (R.ofAxis i)) (centers (Wedge.home R) {i | g.toHead i = b}))
      (g.stated l Q b) ((saved g p h Z l).expose b.val) := by
  rw [Guide.stated,ite_eq_left y]
  rintro J w a x r ⟨z,c,e,rfl,_⟩
  refine ⟨z,⟨_,_,e.shift_owner (g:=R.ofAxis) ?_⟩,?_⟩
  · intro k t
    have t' : g.boss k = b := (g.boss_iff _ _).mpr t
    exact ⟨R.hub k,⟨t',congrArg R.hub (R.own _)⟩,R.own _,by rw [R.own]⟩
  · have q : grouped Z g.boss b w a z c := by
      rw [grouped,g.fibers]
      exact e.join
    have r := g.covers (m.shape odd).place b q
    apply (r.contract _).image_eq
    intro i t
    trans g.forward (axis F i)
    · rw [Plate.axis_at,g.entry,show g.stage.pin i = b.val from congrArg Subtype.val t]
      rfl
    rw [g.local_entry ((g.names b i).mp t) y,g.hot_pin b y]

end

/-! The observed contact creates a valid new recorded node, including all its children and the slot for the new head. -/
section

include y m odd u d cl
theorem save (x : Front.Data F) (data : ∀ i k : Fin n, edge x i.val k.val = B i k)
    (pos : 0 < t) (w : ∀ i, g.toHead i = b →
      h' i = Pile.add (h i) t (Wedge.home R i).val (g.coeff i) x i.val)
    (kids : ∀ k, g.boss k = b → Badge α v s p h (R.hub k) {i | R.ofAxis i = k} (Q k))
    (new : v (g.advance p t) b.val (h' b.val).2.1 {i | g.toHead i = b} (g.stated l Q b)) :
    Badge α v s (g.advance p t) h' b.val {i | g.toHead i = b} (g.stated l Q b) := by
  have place : Located (g.born b l Z) {i | g.toHead i = b} := g.born_place b l (m.shape odd)
  have info := Save.inside g b l m odd u d y cl
  have valid := Save.always g b l m odd u d y
  rw [← born g b l (Q:=Q) y] at place info valid
  refine .high (d:=saved g p h Z l) (G:=fun i => Q (R.ofAxis i))
    (g.held _) ?_ pos ?_ ?_ ?_ info ?_ (fun _ _ => rfl)
    place valid (unit g b l y) (exposure g b l m odd y) new
  · obtain ⟨i,e⟩ := g.has_other b
    exact ⟨i.val,e,fun l => i.property ((congrArg Subtype.val e).trans l.symm)⟩
  · intro i y; rw [w _ y]; rfl
  · intro i r; exact (g.growing b y p t i r).symm
  · constructor
    · intro i y; rw [w i y];exact Nat.succ_pos _
    · intro i y; rw [w i y];exact Pile.previous ..
    · intro i y; rw [w i y,Pile.top_add]; rfl
    · intro i y; rw [w i y,Pile.top_add]; rfl
    · intro i y k _; rw [w i y,Pile.top_add];exact data _ _
  · intro i e
    have j := kids (R.ofAxis i) ((g.boss_axis i).trans e.1)
    rw [by_hub] at j
    have f : R.hub (R.ofAxis i) = i := e.2
    rw [f] at j
    exact j

end

end

/-! Update one complete block, charging table changes only to actual new frames. -/
section

include m odd u d cl
theorem border (x : Front.Data F) (data : ∀ i k : Fin n, edge x i.val k.val = B i k)
    (pos : 0 < t) (limit : g.stage.level b.val = 1 → 0 < (h b.val).1 → t ≤ (h b.val).1)
    (fl : Flexible s v)
    (kids : ∀ k, g.boss k = b → Badge α v s p h (R.hub k) {i | R.ofAxis i = k} (Q k))
    (fresh : g.stage.level b.val = 2 → ¬Save.Fused g b →
      v (g.advance p t) b.val (Save.record g x h t b.val).2.1 {i | g.toHead i = b} (g.stated l Q b)) :
    Border α v s (g.advance p t) (Save.record g x h t) b.val {i | g.toHead i = b}
      (Save.expires g b h t) := by
  by_cases a : g.stage.level b.val = 2 ∧ ¬Save.Fused g b
  · have f := (g.hot b.val).mp a.1
    have r : ¬Save.expires g b h t := fun e => by have := a.1;have := e.1;omega
    refine Border.same r ⟨_,save g b l m odd u d f cl x data pos ?_ kids (fresh a.1 a.2)⟩
    intro i e
    rw [Save.record,e,ite_eq_right a.2,Save.update,Save.stage_at g b i e,ite_eq_left a.1]
  exact rest g b odd x fl a (kids _ ((g.boss_axis b.val).trans (g.held b))) limit

end

end Badge
end

end NR53.Phys
