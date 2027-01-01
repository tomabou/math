import WLMI.Pairs.Plane

/-!
# A common contract for one split and for a complete call

A split retains the reference transversal, makes the weight within the
specified error of a function of the new classes, and, if the supplied
choice is the reference, supplies a price certificate on the old family.
This permits a second pass on a candidate chosen by a first pass.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Function Matrix
variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {P Q R : Rule ι} {a b h : Choice ι} {u p v z : Paint ι}
  {w : ι → ℝ} {D B E M L : ℝ}

abbrev Notes (ι : Type) := Paint ι × Paint ι × Paint ι
abbrev Decision (ι : Type) := Choice ι × Notes ι
abbrev Update (K ι : Type) := Rep K ι × Notes ι

def Close (w : ι → ℝ) (z : Paint ι) (L : ℝ) :=
  ∀ i, |w i - diff z i| ≤ L

structure Restricts (P Q : Rule ι) (w : ι → ℝ) (a h : Choice ι) (y : Notes ι)
    (L E M : ℝ) : Prop where
  face : Filter P Q y.1
  live : Q (pick a)
  flat : Flat y.1 y.2.1
  near : Close w y.2.1 L
  exact : h = a → diff y.2.2 = w
  checks : h = a → Bonds P Q a y.2.2 E M

structure Success (P : Rule ι) (w : ι → ℝ) (a h : Choice ι)
    (r : Decision ι) (L E M : ℝ) : Prop where
  valid : Restricts P (bestFace P r.2.1 (pick r.1)) w a h r.2 L E M
  selected : P (pick r.1)
  units : UnitSteps r.2.1 (Fintype.card (Color ι))

def Worked (A : Rep K ι) (w : ι → ℝ) (a h : Choice ι)
    (r : Update K ι) (L E M : ℝ) :=
  Restricts (law A) (law r.1) w a h r.2 L E M

def note (b : Choice ι) (z : Paint ι) (M : ℝ) : Decision ι :=
  (b,height z M,base z M,z)

theorem Response.success {H : ℝ} (r : Response P w b z E) (ha : Aim P w a H)
    (hs : Exchange P) (hn : 0 ≤ H) (hm : 0 ≤ M) (hb : H+E ≤ M) :
    Success P w a h (note b z M) (Fintype.card (Color ι)*M) (H+E) M := by
  obtain ⟨hf,hl,_,hc⟩ := terrace r ha hs hn hb
  refine ⟨⟨hf,hl,base_flat hm z,?_,fun _ => r.colors,fun _ => hc⟩,r.live,height_ok z hm⟩
  rw [← r.colors]
  exact base_error z hm

variable {A U : Rep K ι} {x : Decision ι} {y : Update K ι}

theorem Success.basis (hx : Success P w a h x L E M) :
    bestFace P x.2.1 (pick x.1) (pick x.1) := ⟨hx.selected,rfl⟩

theorem Restricts.finish {y : Notes ι} (hy : Restricts P Q w a h y L E M)
    (hb : Q (pick b)) (hu : UnitSteps y.1 (Fintype.card (Color ι))) :
    Success P w a h (b,y) L E M := by
  have he : Q = bestFace P y.1 (pick b) := by
    funext f; exact propext (hy.face.iff hb)
  exact ⟨he ▸ hy,hy.face.old hb,hu⟩

theorem Restricts.weaken {y : Notes ι} {L' E' M' : ℝ} (hy : Restricts P Q w a h y L E M)
    (hl : L ≤ L') (he : E ≤ E') (hm : M' ≤ M) :
    Restricts P Q w a h y L' E' M' :=
  ⟨hy.face,hy.live,hy.flat,fun _i => (hy.near _).trans hl,hy.exact,
    fun hh => (hy.checks hh).mono he hm⟩

theorem Restricts.label {y : Notes ι} (hy : Restricts (law A) (law U) w a h y L E M)
    (e : κ ≃ ι) :
    Restricts (law (Flag.label e A)) (law (Flag.label e U)) (w ∘ e) (a ∘ e) (h ∘ e)
      (ink e y.1,ink e y.2.1,ink e y.2.2) L E M := by
  have hin : h ∘ e = a ∘ e → h = a := fun he =>
    funext fun i => by simpa using congrFun he (e.symm i)
  exact ⟨hy.face.label e,(label_pick _ _ _).mpr hy.live,hy.flat.label e,fun i => hy.near (e i),
    fun hh => by rw [diff_ink,hy.exact (hin hh)],fun hh => (hy.checks (hin hh)).label e⟩

theorem Restricts.optimal {y : Notes ι} (hy : Restricts P Q w a h y 0 E M)
    (ha : Aim P w a 0) (hs : Exchange P) (hb : Q (pick b)) : Aim P w b 0 := by
  have hw : w = diff y.2.1 := funext fun i =>
    sub_eq_zero.mp (abs_nonpos_iff.mp (hy.near i))
  exact ha.exact hy.face hy.flat hs hy.live hw hb

end WLMI.Flag
end

/-! # Transporting a decision back to the parent -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Function Matrix
variable {K ι κ : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {A : Rep K (ι ⊕ κ)} {U : Rep K ι} {d : Decision ι}
  {a h : Choice (ι ⊕ κ)} {w : ι ⊕ κ → ℝ} {p z : Paint ι}
  {M C F E δ L : ℝ} {x : κ → K} {l t : κ → ℝ} {g : ℝ → ℝ}

def prolong (d : Decision ι) (g : ℝ → ℝ) (l : κ → ℝ) : Paint (ι ⊕ κ) :=
  g ∘ spread d.2.1 l

theorem prolong_near (d : Decision ι) (hg : ∀ i, g (d.2.1 i) = d.2.2.1 i)
    (hc : Close (w ∘ Sum.inl) d.2.2.1 L) (ho : ∀ j, |w (.inr j)| ≤ L) :
    Close w (prolong d g l) L := by
  intro i
  cases i with
  | inl i =>
    have := hc i
    simp only [diff,prolong,Function.comp_apply,spread,Sum.elim_inl,hg]
    exact this
  | inr j => simpa [diff,prolong,spread] using ho j

def reinstated (A : Rep K (ι ⊕ κ)) (d : Decision ι) (w : ι ⊕ κ → ℝ)
    (h : Choice (ι ⊕ κ)) (C E : ℝ) (x : κ → K) (l t : κ → ℝ) (g : ℝ → ℝ) :
    Update K (ι ⊕ κ) :=
  (reflect A x (pick d.1) d.2.1 l, spread d.2.1 l, prolong d g l,
    restore d.2.1 d.2.2.2 (left h) C E (offset d.2.1 d.2.2.2 C) t l (w ∘ Sum.inr))

theorem reinstated_ok (ha : law A (pick a))
    (hs : Protect (project (law A)) (law U) (pick (left a)))
    (hp : Exchange (project (law A)))
    (hy : Success (law U) (w ∘ Sum.inl) (left a) (left h) d L E M)
    (hu : Reliable A (pick d.1) x)
    (hl : l = levels (law A) (pick d.1) d.2.1)
    (hg : ∀ i, g (d.2.1 i) = d.2.2.1 i)
    (hu' : h = a → ∃ x, Reliable A (pick (left a)) x)
    (ht : h = a → t = refill A d.2.1 d.2.2.2 (left a) C E)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hd : 0 ≤ δ) (hw : ∀ j, |w (.inr j)| ≤ δ)
    (hm : C * Fintype.card (Color ι) ≤ M) :
    Worked A w a h (reinstated A d w h C E x l t g)
      (max L δ) (E+2*δ) (C-(E+2*δ)) := by
  subst l
  have hh := hs.recover hp hy.valid.face hy.valid.live hy.basis hy.units.1.lo hu
  have h₁ : law (reflect A x (pick d.1) d.2.1 (levels (law A) (pick d.1) d.2.1)) (pick a) := by
    have hr := hh.2.1 (right a)
    rw [← pick_cat,cat_eq] at hr
    exact hr ha
  have h₂ := prolong_near (w:=w) (L:=max L δ) (l:=levels (law A) (pick d.1) d.2.1) d
    hg (fun i => (hy.valid.near i).trans (le_max_left _ _))
    (fun j => (hw j).trans (le_max_right _ _))
  refine ⟨hh.1,h₁,fun _ _ heq => congrArg g heq,h₂,?_,?_⟩
  · intro heq
    exact restore_diff _ _ _ _ _ _ _ _ (hy.valid.exact (congrArg left heq))
  · intro heq
    obtain ⟨x₁,hx₁⟩ := hu' heq
    have hb := hy.valid.checks (congrArg left heq)
    dsimp only [reinstated]
    rw [ht heq,heq]
    exact restore_ok hs hh.1 h₁ (Steps.spread hy.units (by positivity)) hy.units.1
      hy.valid.face hy.valid.live hb hm hx₁ hc he hd hw

end WLMI.Flag
end

/-! # Forming the lifted labels, residuals and cut in finite arrays -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Function Model Model.Build Matrix
variable {K : Type} [Field K] [DecidableEq K] {n m t : ℕ}

abbrev Memo (n : ℕ) := Decision (Fin n)
abbrev Reply (K : Type) (n : ℕ) := Update K (Fin n)

def catP (p : Price n) (q : Price m) : Price (n+m) :=
  fun e => catV (fun i => p (i,e.2)) (fun j => q (j,e.2)) e.1

def stretch (p : Price n) (l : Wt m) : Price (n+m) :=
  catP p (fun e => l e.1)

def lookup (p u : Price n) (x : ℝ) :=
  high u (fun i => decide (p i = x))

theorem lookup_eq {p u : Price n} (h : Flat p u) (e : Color (Fin n)) :
    lookup p u (p e) = u e := by
  obtain ⟨i,hi,hg⟩ := high_point (fun i => decide (p i = p e)) u (e:=e) (by simp)
  exact hg.trans (h i e (of_decide_eq_true hi))

theorem ink_stretch (p : Price n) (l : Wt m) :
    ink (slot n m) (stretch p l) = spread p l := by
  funext e
  obtain ⟨i,b⟩ := e
  cases i with
  | inl i => exact cat_first _ _ i
  | inr j => exact cat_last _ _ j

def extended (d : Memo n) (l : Wt m) : Price (n+m) :=
  lookup d.2.1 d.2.2.1 ∘ stretch d.2.1 l

def fullZ (d : Memo n) (w : Wt (n+m)) (C : ℝ) (l t : Wt m) :=
  catP (fun e => d.2.2.2 e + offset d.2.1 d.2.2.2 C)
    (fun e => t e.1 + C*l e.1 + red (tailV w) e)

theorem fullZ_eq (d : Memo n) (w : Wt (n+m)) (C E : ℝ) (l t : Wt m)
    (a : Colors n) :
    ink (slot n m) (fullZ d w C l t) = restore d.2.1 d.2.2.2 a C E
      (offset d.2.1 d.2.2.2 C) t l (tailV w) := by
  funext e
  obtain ⟨i,b⟩ := e
  cases i with
  | inl i =>
    change catV (fun j => d.2.2.2 (j,b) + _) _ (lo m i) = _
    rw [cat_first]
    simp only [restore,combineZ,spread,polish,patch,Sum.elim_inl]
    split <;> ring
  | inr j =>
    change catV _ (fun i => t i + C*l i + red (tailV w) (i,b)) (hi n j) = _
    rw [cat_last]; rfl

def shade (D : Family K (n+m)) (d : Memo n) (w : Wt (n+m)) (C : ℝ) (l t : Wt m) :
    Reply K (n+m) :=
  let x := catV (d.2.1 ∘ pick d.1) l
  let p := stretch d.2.1 l
  (cut D x p,p,extended d l,fullZ d w C l t)

def pivotNote (A : Family K (n+m)) (d : Memo n) (w : Wt (n+m)) (h : Colors (n+m))
    (C E : ℝ) (x : Vec K m) : Reply K (n+m) :=
  let D := frame A d.1 x
  let l := rates D d.2.1
  let t := rates (frame A (headV h) x) (changeColor (headV h) d.2.1 d.2.2.2 C E)
  shade D d w C l t

theorem shade_eq (A : Family K (n+m)) (d : Memo n) (w : Wt (n+m)) (h : Colors (n+m))
    (C E : ℝ) (l t : Wt m) (x : Vec K m) :
    let r := shade (frame A d.1 x) d w C l t
    let i := slot n m
    reinstated (divide A) d (w ∘ i) (h ∘ i) C E x l t (lookup d.2.1 d.2.2.1) =
      (divide r.1,ink i r.2.1,ink i r.2.2.1,ink i r.2.2.2) := by
  simp only [shade,reinstated,prolong,reflect]
  have hx : rows d.2.1 (pick d.1) l = catV (d.2.1 ∘ pick d.1) l ∘ slot n m :=
    (cat_slot ..).symm
  rw [← frame_eq,hx,← ink_stretch,divide,cut_label]
  rw [fullZ_eq _ _ _ E _ _ (headV h)]
  rfl

theorem worked_divide {A : Family K (n+m)} {w : Wt (n+m)} {a h : Colors (n+m)}
    {r : Reply K (n+m)} {L E M : ℝ}
    (hx : Worked (divide A) (w ∘ slot n m) (a ∘ slot n m) (h ∘ slot n m)
      (divide r.1,ink (slot n m) r.2.1,ink (slot n m) r.2.2.1,ink (slot n m) r.2.2.2)
        L E M) : Worked A w a h r L E M := by
  have hm := Restricts.label hx (slot n m).symm
  simpa only [Worked,divide,label_back,ink_back,comp_assoc,Equiv.self_comp_symm,comp_id,
    Prod.mk.eta] using hm

end WLMI.Flag
end

/-! # Accuracy, survival, and certification after a paired recursive call -/
noncomputable section
namespace WLMI.Flag
open Function LV
variable {K S : Type} [Field K] [DecidableEq K] [Fintype S] {n m : ℕ}
  {A : Family K (n+m)} {D : Family K n} {d : Memo n}
  {w : Wt (n+m)} {a h : Colors (n+m)} {v : S → K}
  {C E L M δ H : ℝ} {x : Vec K m}

abbrev Protected (A : Family K (n+m)) (D : Family K n) (a : Colors (n+m)) :=
  Protect (project (law (divide A))) (law D) (pick (headV a))

omit [DecidableEq K] in
theorem Protect.aim (h : Protected A D a) (ha : Aim (law A) w a H)
    (hd : 0 ≤ δ) (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ δ) :
    Aim (law D) (headV w) (headV a) (H + m*δ) := by
  have hh := (ha.label (slot n m)).project hd hw
  rw [Fintype.card_fin] at hh
  exact hh.restrict (fun _ hh => h.sub hh) h.basis

def firstRisk (n m : ℕ) := Fintype.card (Slice n m) + quota (Fin n) (Fin m)
def lastRisk (n m : ℕ) := 2*risk (Fin n) (Fin m)

theorem first_ok (hv : Injective v) (ha : law A (pick a)) :
    Usually (Fintype.card S) (fun w : Vec S (n+m) =>
      Protected A (quotient A (v ∘ w)) a) (firstRisk n m) := by
  have hh := projected_ok hv ((label_pick (slot n m) A a).mpr ha)
  apply (hh.pull (Equiv.arrowCongr (slot n m).symm (Equiv.refl S))).map
  intro y hy
  rw [quotient_eq]
  exact hy.2

theorem last_ok (hv : Injective v) (hsz : m+m < Fintype.card S)
    (ha : law A (pick a)) (hs : Protected A D a)
    (hy : Success (law D) (headV w) (headV a) (headV h) d L E M)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hd : 0 ≤ δ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ δ)
    (hm : C * Fintype.card (Color (Fin n)) ≤ M) :
    Usually (Fintype.card S) (fun y : Vec S m =>
      Worked A w a h (pivotNote A d w h C E (v ∘ y)) (max L δ) (E+2*δ) (C-(E+2*δ)))
      (lastRisk n m) := by
  have hex := project_exchange hv
    (by simpa using hsz : Fintype.card (Fin m) + Fintype.card (Fin m) < Fintype.card S)
    (divide A)
  rw [lastRisk,two_mul (risk (Fin n) (Fin m))]
  apply ((reliable hv (hs.sub hy.selected)).and (reliable hv (hs.sub hs.basis))).map
  intro y hxy
  obtain ⟨hu,hq⟩ := hxy
  apply worked_divide
  unfold pivotNote
  rw [← shade_eq]
  refine reinstated_ok ((label_pick ..).mpr ha) hs hex hy hu
    (rates_eq hu _) (lookup_eq hy.valid.flat) (fun _ => ⟨_,hq⟩)
    ?_ hc he hd hw hm
  intro hh
  have he' : headV (n:=n) (m:=m) h = headV (n:=n) (m:=m) a :=
    congrArg (fun b => (headV (n:=n) (m:=m) b)) (funext fun i => by
      simpa using congrFun hh ((slot n m).symm i))
  rw [he']
  exact rates_eq hq _

theorem first_count (n m : ℕ) : firstRisk n m ≤ 10*(n+m+1)^3 := by
  simp only [firstRisk,Slice,quota,Color,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_bool]
  ring_nf; omega

theorem last_count (n m : ℕ) : lastRisk n m ≤ 30*(n+m+1)^3 := by
  simp only [lastRisk,risk,shortcuts,Color,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_bool]
  ring_nf; omega

end WLMI.Flag
end

/-! # Compiling a lift with two coordinate changes -/
noncomputable section
namespace WLMI.Flag
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n m k t : ℕ}

def catPCode : Build K (fun z : Price n × Price m => catP z.1 z.2) (300*(n+m+1)) := by
  apply Build.limit
  · let b := catCode (K:=K) (X:=ℝ × ℝ) n m
    let p := ((pair ((atom (.fst (X:=Price n) (Y:=Price m)) (K:=K)).seq (atom .entries))
      ((atom .snd).seq (atom .entries))).seq b).seq (atom .colors)
    apply p.equal
    intro z
    funext e
    obtain ⟨i,c⟩ := e
    obtain ⟨j,rfl⟩ := (slot n m).surjective i
    cases j <;> cases c <;> simp [catP,catV]
  · omega

def stretchCode : Build K (fun z : Price n × Wt m => stretch z.1 z.2) (600*(n+m+1)) := by
  apply Build.limit
  · apply Build.seq (q:=catPCode) (f:=fun z : Price n × Wt m =>
      (z.1,fun e : Color (Fin m) => z.2 e.1))
    apply pair
    · chrom
    · apply colorTable; chrom
  · ring_nf; omega

def extendedCode : Build K (fun z : Memo n × Wt m => extended z.1 z.2)
    (5000*(n+m+1)^2) := by
  apply Build.limit
  · apply share (f:=fun z : Memo n × Wt m => stretch z.1.2.1 z.2)
      (g:=fun z p e => lookup z.1.2.1 z.1.2.2.1 (p e))
      -- the class table is the first paint of the decision
    · exact (pair (atom .fst).proj₂.proj₁ (atom .snd)).seq stretchCode
    · apply colorTable
      unfold lookup
      apply highCode <;> chrom
  · norm_num; ring_nf; omega

abbrev FullIn (n m : ℕ) := Memo n × Wt (n+m) × ℝ × Wt m × Wt m

def fullZCode : Build K (fun z : FullIn n m =>
    fullZ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (10000*(n+m+1)) := by
  apply Build.limit
  · apply share (f:=fun z : FullIn n m =>
      (offset z.1.2.1 z.1.2.2.2 z.2.2.1,(tailV z.2.1 : Wt m)))
      (g:=fun z r => catP (fun e => z.1.2.2.2 e + r.1)
        (fun e => z.2.2.2.2 e.1 + z.2.2.1*z.2.2.2.1 e.1 + red r.2 e))
    · apply pair
      · apply Build.seq (q:=offsetCode) (f:=fun z : FullIn n m =>
          (z.1.2.1,z.1.2.2.2,z.2.2.1)); chrom
      · exact (atom .snd).proj₁.seq tailCode
    · apply Build.seq (q:=catPCode) (f:=fun z : FullIn n m × ℝ × Wt m =>
        ((fun e => z.1.1.2.2.2 e + z.2.1),
          (fun e : Color (Fin m) =>
            z.1.2.2.2.2 e.1 + z.1.2.2.1*z.1.2.2.2.1 e.1 + red z.2.2 e)))
      apply pair
      · apply colorTable; chrom
      · apply colorTable; unfold red; chrom
  · norm_num; ring_nf; omega

def rowCode : Build K (fun z : Memo n × Wt m => catV (z.1.2.1 ∘ pick z.1.1) z.2)
    (1000*(n+m+1)) := by
  apply Build.limit
  · apply Build.seq (q:=catCode n m) (f:=fun z : Memo n × Wt m => (z.1.2.1 ∘ pick z.1.1,z.2))
    apply pair
    · apply table; simp only [Function.comp_apply,pick]; chrom
    · chrom
  · ring_nf; omega

def shadeCode : Build K (fun z : Family K (n+m) × FullIn n m =>
    shade z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) (30000*(n+m+1)^2) := by
  apply Build.limit
  · let X := Family K (n+m) × FullIn n m
    let v : Build K (fun z : X => (z.2.1,z.2.2.2.2.1)) 30 := by
      apply Build.limit; chrom; decide
    let q := v.seq ((pair (atom .fst).proj₂.proj₁ (atom .snd)).seq stretchCode)
    exact pair ((pair (atom .fst) (pair (v.seq rowCode) q)).seq cutCode)
      (pair q (pair (v.seq extendedCode) ((atom .snd).seq fullZCode)))
  · ring_nf; omega

abbrev Bundle (K : Type) (n m : ℕ) :=
  Family K (n+m) × Memo n × Wt (n+m) × Colors (n+m) × ℝ × ℝ × Vec K m

def pivotNoteCode (L : Glass K (n+m) t) :
    Build K (fun z : Bundle K n m =>
      pivotNote z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
      (60000*(n+m+1)^2+2*t) := by
  apply Build.limit
  · let X := Bundle K n m
    let fr : Build K (fun z : X => frame z.1 z.2.1.1 z.2.2.2.2.2.2)
        (2000*(n+m+1)^2+t) := by
      apply Build.limit
      · apply Build.seq (q:=frameCode L) (f:=fun z : X => (z.1,z.2.1.1,z.2.2.2.2.2.2)); chrom
      · ring_nf; omega
    let hd : Build K (fun z : X => (headV z.2.2.2.1 : Colors n)) (8+30*(n+1)) :=
      (atom .snd).proj₂.proj₂.proj₁.seq headCode
    let fr' := ((pair (atom .fst) (pair hd (atom .snd).proj₂.proj₂.proj₂.proj₂.proj₂)).seq
      (frameCode L))
    let touch := (pair hd (pair (atom .snd).proj₁.proj₂.proj₁
      (pair (atom .snd).proj₁.proj₂.proj₂.proj₂
        (pair (atom .snd).proj₂.proj₂.proj₂.proj₁
          (atom .snd).proj₂.proj₂.proj₂.proj₂.proj₁)))).seq touchCode
    let tt := (fr'.pair touch).seq ratesCode
    apply share (f:=fun z : X => frame z.1 z.2.1.1 z.2.2.2.2.2.2)
      (g:=fun z D => shade D z.2.1 z.2.2.1 z.2.2.2.2.1 (rates D z.2.1.2.1)
        (rates (frame z.1 (headV z.2.2.2.1) z.2.2.2.2.2.2)
          (changeColor (headV z.2.2.2.1) z.2.1.2.1 z.2.1.2.2.2 z.2.2.2.2.1 z.2.2.2.2.2.1))) fr
    exact (pair (atom .snd)
      (pair (atom .fst).proj₂.proj₁ (pair (atom .fst).proj₂.proj₂.proj₁
        (pair (atom .fst).proj₂.proj₂.proj₂.proj₂.proj₁
          (pair ((pair (atom .snd) (atom .fst).proj₂.proj₁.proj₂.proj₁).seq ratesCode)
            ((atom .fst).seq tt)))))).seq shadeCode
  · ring_nf; omega

end WLMI.Flag
end
