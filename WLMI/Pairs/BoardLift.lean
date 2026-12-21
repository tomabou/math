import WLMI.Pairs.BoardRate

/-! # Returning the face of a projected problem in narrow coordinates -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin
open Matrix Function WLMI.Flag Finset Model LV
variable {K S : Type} [Field K] [DecidableEq K] [Fintype S]
  {n m r t : ℕ} {A : Pack K (n+m) r} {b : Colors n} {x : Vec K m}
  {p : Price n}

def target (b : Colors n) (p : Price n) (l : Wt m) := catV (p ∘ pick b) l

theorem respect (i : Fin (n+m)) (hx : Reliable (divide (view A)) (pick b) x)
    (hp : Dom (project (law (divide (view A)))) (pick b) p) (hn : ∀ e, 0 ≤ p e) :
    let l := rates (frame (view A) b x) p
    (plan i A b x).Respect (target b p l) (stretch p l) := by
  let D := divide (view A)
  let l := levels (law D) (pick b) p
  have h := Board.placed i (regular hx)
  have he : ∀ j, (plan i A b x).active j = flags b m j := fun _ => rfl
  dsimp only
  rw [rates_eq hx]
  refine ⟨h.list,fun j hj => ⟨?_,h.unit j hj⟩,?_,?_,?_⟩
  · rw [he] at hj
    obtain ⟨u,rfl⟩ := (slot n m).surjective j
    cases u with
    | inl j =>
      change flags b m (lo m j) = true at hj
      simp only [flags,cat_first] at hj
      change Board.rd (stretch p l) (lo m j) = target b p l (lo m j)
      simp [Board.rd,stretch,catP,target,pick,hj]
    | inr j =>
      change flags b m (hi n j) = true at hj
      simp [flags] at hj
  · intro j hj
    obtain ⟨u,rfl⟩ := (slot n m).surjective j
    cases u with
    | inl j =>
      refine ⟨?_,.inl (h.beta0 j hj)⟩
      rw [he] at hj
      change flags b m (lo m j) = false at hj
      simp only [flags,cat_first] at hj
      change Board.bl (stretch p l) (lo m j) = target b p l (lo m j)
      simp [Board.bl,stretch,catP,target,pick,hj]
    | inr j =>
      refine ⟨?_,.inr ?_⟩
      · change Board.bl (stretch p l) (hi n j) = target b p l (hi n j)
        simp [Board.bl,stretch,catP,target]
      · change Board.bl (stretch p l) (hi n j) = Board.rd (stretch p l) (hi n j)
        simp [Board.bl,Board.rd,stretch,catP]
  · rw [plan_eq i (regular hx)]
    have hf := hx.upper hp hn
    rw [← frame_eq,← ink_stretch,show rows p (pick b) l = target b p l ∘ slot n m from
      (cat_slot ..).symm] at hf
    rintro j ⟨k,c⟩ hj
    obtain ⟨j,rfl⟩ := (slot n m).surjective j
    obtain ⟨k,rfl⟩ := (slot n m).surjective k
    exact hf j (k,c) hj
  · intro j
    obtain ⟨j,rfl⟩ := (slot n m).surjective j
    change 0 ≤ (catV (p ∘ pick b) l ∘ slot n m) j
    rw [cat_slot]
    cases j
    · exact hn _
    · exact top_nonneg ..

abbrev Panel (K : Type) (n r : ℕ) := Board K n r × Notes (Fin n)
abbrev Cut (K : Type) (n r : ℕ) := Pack K n r × Notes (Fin n)

variable (L : Lens K (n+m) r t) (i : Fin (n+m))

def shape (B : Board K (n+m) r) (d : Memo n) (w : Wt (n+m)) (C : ℝ) (l u : Wt m) :
    Panel K (n+m) r :=
  let z := stretch d.2.1 l
  let g := L.find B.Y (Board.rd z)
  (B.trim (target d.1 d.2.1 l) z g.1 g.2,z,extended d l,fullZ d w C l u)

def rise (A : Pack K (n+m) r) (d : Memo n) (w : Wt (n+m)) (h : Colors (n+m))
    (C E : ℝ) (x : Vec K m) : Panel K (n+m) r :=
  let B := plan i A d.1 x
  let l := see L B d.2.1
  let u := see L (plan i A (headV h) x) (changeColor (headV h) d.2.1 d.2.2.2 C E)
  shape L B d w C l u

def unpack (D : Panel K n r) : Reply K n := (D.1.showA,D.2)

theorem shape_eq {d : Memo n} (w : Wt (n+m)) (C : ℝ) (u : Wt m)
    (hx : Reliable (divide (view A)) (pick d.1) x)
    (hp : Dom (project (law (divide (view A)))) (pick d.1) d.2.1)
    (hn : ∀ e, 0 ≤ d.2.1 e) :
    let B := plan i A d.1 x
    unpack (shape L B d w C (see L B d.2.1) u) =
      shade (frame (view A) d.1 x) d w C (rates (frame (view A) d.1 x) d.2.1) u := by
  dsimp only
  rw [see_ok L (Board.placed i (regular hx)),plan_eq i (regular hx)]
  unfold unpack shape shade
  simp only
  rw [(respect i hx hp hn).trim_ok (L.ok ..),plan_eq i (regular hx)]
  rfl

variable {D : Family K n} {d : Memo n} {a h : Colors (n+m)} {v : S → K}
  {w : Wt (n+m)} {C E F M δ : ℝ}

theorem rise_ok (hv : Injective v) (hsz : m+m < Fintype.card S)
    (ha : law (view A) (pick a)) (hs : Protected (view A) D a)
    (hy : Success (law D) (headV w) (headV a) (headV h) d F E M)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hd : 0 ≤ δ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ δ)
    (hm : C * Fintype.card (Color (Fin n)) ≤ M) :
    Usually (Fintype.card S) (fun y : Vec S m =>
      Worked (view A) w a h (unpack (rise L i A d w h C E (v ∘ y)))
        (max F δ) (E+2*δ) (C-(E+2*δ))) (lastRisk n m) := by
  have hex := project_exchange hv
    (by simpa using hsz : Fintype.card (Fin m) + Fintype.card (Fin m) < Fintype.card S)
    (divide (view A))
  rw [lastRisk,two_mul (risk (Fin n) (Fin m))]
  apply ((reliable hv (hs.sub hy.selected)).and (reliable hv (hs.sub hs.basis))).map
  rintro y ⟨hu,hq⟩
  have hl := hs.transport hex hy.valid.face hy.valid.live hy.basis
  unfold rise
  rw [shape_eq L i w C _ hu hl hy.units.1.lo]
  apply worked_divide
  rw [← shade_eq]
  refine reinstated_ok ((label_pick ..).mpr ha) hs hex hy hu
    (rates_eq hu _) (lookup_eq hy.valid.flat) (fun _ => ⟨_,hq⟩)
    ?_ hc he hd hw hm
  intro hh
  have he' : headV (n:=n) (m:=m) h = headV (n:=n) (m:=m) a :=
    congrArg (fun b => (headV (n:=n) (m:=m) b)) (funext fun i => by
      simpa using congrFun hh ((slot n m).symm i))
  rw [he',see_ok L (Board.placed i (regular hq)),plan_eq i (regular hq)]
  exact rates_eq hq _

def narrow (D : Panel K n r) (v : Vec K n) : Cut K n r := (D.1.rebase v,D.2)
def showCut (D : Cut K n r) : Reply K n := (view D.1,D.2)

theorem narrow_ok (hv : Injective v) {D : Panel K (n+m) r}
    (hu : Worked (view A) w a h (unpack D) F E M) :
    Usually (Fintype.card S) (fun y : Vec S (n+m) =>
      Worked (view A) w a h (showCut (narrow D (v ∘ y))) F E M) (n+m) := by
  have hh := gross_ok hv hu.live
  rw [Fintype.card_fin] at hh
  apply hh.map
  intro y hy
  have hn : law (view (D.1.rebase (v ∘ y))) = law D.1.showA := by
    rw [Board.rebase_ok hy]
    funext f
    apply propext
    rw [law,law,num_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact ⟨right_ne_zero_of_mul,mul_ne_zero (inv_ne_zero hy)⟩
  simp only [Worked,showCut,narrow,hn]
  exact hu

end WLMI.Skin
