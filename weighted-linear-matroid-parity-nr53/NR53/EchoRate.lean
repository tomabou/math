import NR53.Continue
import NR53.StageFuel
import NR53.Visibility

/-! A proposed shear on the old parts is tested against the tight scalar entries. Only active and unreached axes are needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs.Echo
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H} {b : Stage I} {f : I → F} {x z : I → F}

section

def line (b : Stage I) (f : I → F) (i : I) :=
  axis F i - f i • axis F (b.pin i)

def label (R : Hubs D H) (b : Stage I) (k : H) := b.level (R.hub k)

def loose (b : Stage I) (i : I) := Falling b i ∨ b.level i = 0

structure Pass (R : Hubs D H) (b : Stage I) (f : I → F) : Prop where
  was : ∀ i, b.pin i = R.hub (R.ofAxis i)
  shear : ∀ i, f i ≠ 0 → b.level i = 2 ∧ b.pin i ≠ i
  head : ∀ i, loose b i → D.c ⬝ᵥ line b f i = 0
  cross : ∀ i j, Falling b i → loose b j → b.pin i ≠ b.pin j →
    line b f i ⬝ᵥ D.B *ᵥ line b f j = 0

def localSpace (R : Hubs D H) (b : Stage I) (f : I → F) (k : H) (x : I → F) :=
  ∀ z : I → F, (∀ i, R.ofAxis i = k → loose b i → z ⬝ᵥ line b f i = 0) → z ⬝ᵥ x = 0

def normal (R : Hubs D H) (f : I → F) (k : H) (i : I) :=
  if R.ofAxis i = k then (if i = R.hub k then 1 else f i) else 0

theorem top (R : Hubs D H) (f : I → F) (k : H) :
    normal R f k (R.hub k) = 1 := by simp [normal,R.own]

theorem vanishes (z : I → F) :
    z ⬝ᵥ line b f i = z i - f i * z (b.pin i) := by
  rw [line,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul]

namespace Pass
variable (h : Pass R b f)
include h

theorem lab (a : R.ofAxis i = k) : b.level i = label R b k := by
  rw [label,← a,← h.was,b.common]

theorem own (k : H) : b.pin (R.hub k) = R.hub k := by rw [h.was,R.own]

theorem flat (i : I) (a : b.level i ≠ 2 ∨ b.pin i = i) : line b f i = axis F i := by
  have t : f i = 0 := by
    by_contra z
    have u := h.shear i z
    exact a.elim (fun v => v u.1) u.2
  simp [line,t]

theorem cap (u : label R b k = 2) (p : R.On id k x)
    (d : normal R f k ⬝ᵥ x = 0) : localSpace R b f k x := by
  intro z a
  rw [← mul_zero (z (R.hub k)),← d,dotProduct,dotProduct,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases m : R.ofAxis i = k
  · by_cases l : i = R.hub k
    · subst i
      rw [top,one_mul]
    have r : b.pin i = R.hub k := (h.was _).trans (congrArg R.hub m)
    have q := a i m (.inl (.inl ⟨(h.lab m).trans u,fun e => l (e.symm.trans r)⟩))
    rw [vanishes,r,sub_eq_zero] at q
    rw [q,normal,ite_eq_left m,ite_eq_right l,mul_comm (f i),mul_assoc]
  · rw [p i m,mul_zero,mul_zero,mul_zero]

theorem narrow (u : label R b k = 1) (a : F) :
    localSpace R b f k (a • axis F (R.hub k)) := by
  intro z p
  have t := p _ (R.own k) (.inl (.inr ⟨u,h.own k⟩))
  rw [h.flat _ (.inr (h.own k))] at t
  rw [dotProduct_smul,t,smul_zero]

theorem dark (u : ¬label R b k ≠ 0) (p : R.On id k x) :
    localSpace R b f k x := by
  intro z a
  apply sum_eq_zero
  intro i _
  by_cases e : R.ofAxis i = k
  · have t := (h.lab e).trans (not_not.mp u)
    have q := a i e (.inr t)
    rw [h.flat _ (.inl (by omega)),dot_axis] at q
    rw [q,zero_mul]
  · rw [p i e,mul_zero]

end Pass

end

/-! The tested directions give an upper certificate for the complete response space, including every unreached part. -/
namespace Pass
variable (h : Pass R b f)

section

include h

theorem thin (k) (q : label R b k ≠ 0) :
    R.Thin id k (localSpace R b f k) := by
  have t : label R b k ≤ 2 := b.max _
  by_cases v : label R b k = 2
  · exact .inl ⟨_,fun _ => h.cap v⟩
  exact .inr ⟨k,fun _ y => y,fun _ => h.narrow (by omega) _⟩

theorem apart (k) (q : label R b k ≠ 0) (l) (e : k ≠ l)
    (x) (a : localSpace R b f k x) (y) (c : localSpace R b f l y) :
    x ⬝ᵥ D.B *ᵥ y = 0 := by
  rw [dotProduct_comm]
  apply a
  intro i u t
  rw [dotProduct_comm,D.form.skew,neg_eq_zero,dotProduct_comm]
  apply c
  intro j v w
  rw [dotProduct_comm,D.form.skew,neg_eq_zero]
  apply h.cross _ _ (t.resolve_right (by rw [h.lab u];exact q)) w
  rw [h.was,h.was,u,v]
  exact fun r => e (by simpa only [R.own] using congrArg R.ofAxis r)

def cover (h : Pass R b f) : R.Envelope H :=
  R.envelope id (fun k => label R b k ≠ 0) (localSpace R b f)
    (fun _ _ a => a _ (fun i _ => h.head i)) h.apart h.thin
    (fun _ t _ => h.dark t)

variable [Fintype H]
theorem test (a : x ∈ R.W univ D.c)
    (d : ∀ i, Falling b i → z ⬝ᵥ line b f i = 0) : z ⬝ᵥ x = 0 := by
  apply h.cover.test a
  intro k q y m
  change label R b k ≠ 0 at q
  change localSpace R b f k y at m
  exact m _ (fun i u t => d _ (t.resolve_right (by rw [h.lab u];exact q)))

end

/-! A successful test detects both the silent blocks and the hyperplanes at their original centers. -/
section

include h
variable [Fintype H] {g : Guide E}

theorem nonfull (v : E.Visible) (r : label R b k ≠ 2) : ¬E.full k := by
  have y : loose b (R.hub k) := by
    have t : label R b k ≤ 2 := b.max _
    by_cases z : label R b k = 0
    · exact .inr z
    exact .inl (.inr ⟨by change label R b k = 1;omega,h.own k⟩)
  have a := h.head _ y
  have w := h.flat _ (Or.inr (h.own k))
  rw [w,dot_axis] at a
  apply v k a
  rw [R.blocks_iff]
  intro x p
  apply h.test p
  intro i t
  change (D.B *ᵥ line b f i) (R.hub k) = 0
  by_cases q : R.ofAxis i = k
  · have e : R.hub k = i := by
      have j := t.resolve_left (fun z => r ((h.lab q).symm.trans z.1))
      rw [← q,← h.was,j.2]
    rw [← e,w]
    have d := D.form (axis F (R.hub k))
    rw [axis_dot] at d
    exact d
  have z := h.cross _ _ t y (by
    rw [h.own,h.was]
    exact fun a => q (by simpa only [R.own] using congrArg R.ofAxis a))
  rw [D.form.skew,w,axis_dot,neg_eq_zero] at z
  exact z

theorem sleeping (v : E.Visible) (r : label R b k = 0) : E.dark k := by
  by_contra n
  have t := E.pivot_member (h.nonfull v (by omega : label R b k ≠ 2)) n
  have d : axis F (R.hub k) ⬝ᵥ axis F (R.hub k) = 0 := by
    apply h.test t
    intro i g
    have q : R.ofAxis i ≠ k := by
      intro j
      have u := (h.lab j).trans r
      unfold Falling at g
      omega
    have e : i ≠ R.hub k := by rintro rfl;exact q (R.own k)
    have l : b.pin i ≠ R.hub k := by
      rw [h.was]
      exact fun y => q (by simpa only [R.own] using congrArg R.ofAxis y)
    simp [vanishes,axis,e,l]
  simp [axis] at d

theorem equation (u : label R b k = 2) (a : x ∈ R.W univ D.c) :
    normal R f k ⬝ᵥ x = 0 := by
  apply h.test a
  intro i t
  rw [vanishes,h.was]
  by_cases q : R.ofAxis i = k
  · have r := (h.lab q).trans u
    have w := t.resolve_right (fun m => by omega)
    have e : i ≠ R.hub k := by rw [← q,← h.was];exact Ne.symm w.2
    rw [q,top,mul_one,normal,ite_eq_left q,ite_eq_right e,sub_self]
  · simp [normal,q,R.own]

end

/-! Surjectivity onto the old active coordinates and the tested upper certificate determine all the new pins and coefficients. -/
section

include h
variable [Fintype H] {g : Guide E}

theorem status (v : E.Visible) (t : Arrives b R) (i : I) :
    g.stage.level i = b.level i := by
  by_cases a : E.full (R.ofAxis i)
  · rw [(g.hot i).mpr a,h.lab (k:=R.ofAxis i) rfl]
    exact (by_contra fun d => (h.nonfull v (Ne.symm d)) a)
  have l := t.level a
  have p := mt (g.hot i).mp a
  have u := g.stage.max i
  have y : g.stage.level i = 0 ↔ b.level i = 0 := by
    rw [g.cold]
    exact ⟨l.2,fun z => h.sleeping v ((h.lab rfl).symm.trans z)⟩
  omega

theorem inside (v : E.Visible) (g : Guide E) (a : E.full k) :
    R.ofAxis (g.pin k) = k := by
  have u : label R b k = 2 := by_contra fun l => h.nonfull v l a
  by_contra e
  have d : R.hub k ≠ g.pin k := by rintro y;exact e (by rw [← y,R.own])
  have w : g.active (R.hub k) := by rw [Guide.active,Guide.point,R.own,ite_eq_left a];exact d
  have z := h.equation u (g.member w)
  rw [Guide.vec,dotProduct_sub,dot_axis,dotProduct_smul,dot_axis,top,Guide.point,R.own] at z
  simp [normal,e] at z

theorem single (v : E.Visible) (g : Guide E) (a : E.full k) :
    ∀ l, E.together k l → l = k := by
  intro l e
  rw [← h.inside v g ((E.same e).mp a),← g.group.mpr e]
  exact h.inside v g a

theorem same (v : E.Visible) (t : Arrives b R) (p : Prefer g) :
    g.stage = b := by
  apply Stage.same_ext
  intro i
  refine ⟨?_,h.status v t i⟩
  rw [h.was]
  by_cases a : E.full (R.ofAxis i)
  · have r : b.level i = 2 := (h.status (g:=g) v t i).symm.trans ((g.hot i).mpr a)
    have u := h.single v g a
    exact (ite_eq_left a : g.who i = g.point i).trans (p _ a u (t.normal a r u))
  exact (ite_eq_right a : g.who i = _)

theorem unique (v : E.Visible) (t : Arrives b R) (p : Prefer g) :
    g.coeff = f := by
  have e := h.same v t p
  funext i
  by_cases r : E.full (R.ofAxis i) ∧ i ≠ g.point i
  · have y : g.stage.pin i = g.point i := ite_eq_left r.1
    have q : b.pin i = g.point i := by rw [← e,y]
    have u : g.active i := by rw [Guide.active,ite_eq_left r.1];exact r.2
    have a : label R b (R.ofAxis i) = 2 :=
      (h.lab rfl).symm.trans (e ▸ (g.hot i).mpr r.1)
    have b₀ : g.point i = R.hub (R.ofAxis i) := q.symm.trans (h.was i)
    have m := h.equation a (g.member u)
    have d := r.2
    rw [b₀] at d
    rw [Guide.vec,dotProduct_sub,dot_axis,dotProduct_smul,dot_axis,b₀,top,smul_eq_mul,mul_one,
      normal,ite_eq_left rfl,ite_eq_right d,sub_eq_zero] at m
    exact m.symm
  rw [Guide.coeff,ite_eq_right r]
  by_contra d
  obtain ⟨a,l⟩ := h.shear i (Ne.symm d)
  rw [← e] at a l
  have w := (g.hot i).mp a
  exact r ⟨w,fun y => l ((ite_eq_left w : g.who i = _).trans y.symm)⟩

end

end Pass

/-! The canonical scan always supplies a passing vector when its output stage agrees with the previous one. -/
section
variable (g : Guide E)

theorem line_eq (i) : line g.stage g.coeff i = g.vec i := by
  by_cases u : E.full (R.ofAxis i)
  · have a : g.stage.pin i = g.point i := ite_eq_left u
    rw [line,a,Guide.vec]
  simp [line,Guide.vec,Guide.coeff,u]

theorem nonzero (i) (a : g.coeff i ≠ 0) :
    g.stage.level i = 2 ∧ g.stage.pin i ≠ i := by
  have m : E.full (R.ofAxis i) ∧ i ≠ g.point i := by
    by_contra p
    exact a (ite_eq_right p)
  exact ⟨(g.hot i).mpr m.1,by rw [show g.stage.pin i = g.point i from ite_eq_left m.1]
                              exact m.2.symm⟩

theorem passes (t : Arrives b R) (e : g.stage = b) : Pass R b g.coeff := by
  subst b
  refine ⟨t.was,nonzero g,fun i q => ?_,fun i j a v h => ?_⟩
  · rw [line_eq]
    exact g.silence (q.imp (g.falling i).mp (g.cold i).mp)
  · rw [line_eq,line_eq]
    rcases v with v|v
    · exact g.clear ((g.falling i).mp a) ((g.falling j).mp v)
        (fun e => h (g.joined.mpr e))
    exact g.dark ((g.falling i).mp a) ((g.cold j).mp v)

end

/-! The upper certificate can equivalently be checked with the three scalar velocities. -/
section

def rate (b : Stage I) (i : I) : ℤ :=
  if b.level i = 0 then 0 else if b.level i = 2 then (if b.pin i = i then 1 else -1)
    else (if b.pin i = i then -1 else 1)

theorem active : rate b i = -1 ↔ Falling b i := by
  have := b.max i
  unfold rate Falling
  split_ifs <;> grind

theorem still : rate b i = 0 ↔ b.level i = 0 := by
  unfold rate
  split_ifs <;> grind

theorem possible (b : Stage I) (i : I) : -1 ≤ rate b i ∧ rate b i ≤ 1 := by
  unfold rate
  split_ifs <;> decide

theorem down : rate b i < 1 ↔ loose b i := by
  have := possible b i
  rw [loose,← active,← still]
  omega

theorem minus : rate b i + rate b j < 0 ↔
    Falling b i ∧ loose b j ∨ Falling b j ∧ loose b i := by
  have := possible b i
  have := possible b j
  rw [← active,← active,← down,← down]
  omega

namespace Pass
variable (h : Pass R b f)
include h

theorem step (u : rate b i + rate b j < 0) (p : b.pin i ≠ b.pin j) :
    line b f i ⬝ᵥ D.B *ᵥ line b f j = 0 := by
  rcases minus.mp u with ⟨a,c⟩|⟨a,c⟩
  · exact h.cross _ _ a c p
  · rw [D.form.skew,h.cross _ _ a c p.symm,neg_zero]

end Pass

end

end NR53.Skew.Hubs.Echo
