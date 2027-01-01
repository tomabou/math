import WLMI.Height.Test

/-! # A guarded dense round with the original return type and elimination count -/
noncomputable section
namespace WLMI.Height
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Model WLMI.Model.Build WLMI.LV

section
variable {K S : Type} [Field K] [DecidableEq K] [Fintype S]
  {n m : ℕ} {v : S → K} {A : Family K (n+m)}
  {D : Family K n} {w : Wt (n+m)} {a h : Colors (n+m)} {d : Memo n} {L C E M δ : ℝ}

theorem denseLiftChecked (hv : Injective v) (hsz : m+m < Fintype.card S)
    (ha : law A (pick a)) (hs : Protected A D a)
    (hy : Success (law D) (headV w) (headV a) (headV h) d L E M)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hd : 0 ≤ δ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ δ)
    (hm : C * Fintype.card (Color (Fin n)) ≤ M) :
    Usually (Fintype.card S) (fun y : Vec S m =>
      DenseGate A d (v ∘ y) ∧
      Worked A w a h (pivotNote A d w h C E (v ∘ y)) (max L δ) (E+2*δ) (C-(E+2*δ)))
      (lastRisk n m) := by
  have hex := project_exchange hv
    (by simpa using hsz : Fintype.card (Fin m) + Fintype.card (Fin m) < Fintype.card S)
    (divide A)
  rw [lastRisk,two_mul (risk (Fin n) (Fin m))]
  apply ((reliable hv (hs.sub hy.selected)).and (reliable hv (hs.sub hs.basis))).map
  rintro y ⟨hu,hq⟩
  have hp := hs.transport hex hy.valid.face hy.valid.live hy.basis
  refine ⟨DenseGate.ofReliable hu hp hy.units.1.lo,?_⟩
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

end
namespace Local

variable {K : Type} [Field K] [DecidableEq K] {l n m t b r q e : ℕ}

def blank {X : Type} : Build K (fun _ : X => (0 : Notes (Fin n))) (150*(n+1)) := by
  let p : Build K (fun _ : X => (0 : Price n)) (40*(n+1)) := by
    apply Build.limit
    · apply colorTable
      exact atom .zero
    · ring_nf; omega
  exact (pair p (pair p p)).limit (by omega)

/-- A single normalization suffices. Re-evaluate its basis columns in
the normalized chart. A failed inverse produced the zero matrix. -/
def complete (D : Family K (n+m)) (a : Colors n) (x : Vec K m) :=
  Test.zero (form D a x - 1)

theorem complete_iff (A : Family K (n+m)) (a : Colors n) (x : Vec K m) :
    complete (frame A a x) a x = true ↔ (form A a x).det ≠ 0 := by
  rw [complete,Test.zero_iff,sub_eq_zero]
  have he : form (frame A a x) a x = (form A a x)⁻¹ * form A a x := by
    ext i j
    obtain ⟨j,rfl⟩ := (slot n m).surjective j
    cases j with
    | inl j =>
      change form _ _ _ i (lo m j) = (_ * form A a x) i (lo m j)
      simp [form,frame,Flag.normalize,Matrix.mul_apply]
    | inr j =>
      change form _ _ _ i (hi n j) = (_ * form A a x) i (hi n j)
      simp only [frame,Flag.normalize,form,Matrix.of_apply,cat_last,Matrix.mul_apply,
        mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
  rw [he]
  constructor
  · intro h hz
    have hh := congrArg Matrix.det h
    simp [Matrix.det_mul,hz] at hh
  · exact fun hd => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)

def completeCode :
    Build K (fun z : Axes K n m => complete z.1 z.2.1 z.2.2) (1500*(n+m+1)^2) := by
  exact ((minus formCode eyeCode).seq Test.zeroCode).limit (by ring_nf; omega)


abbrev Data (K : Type) (n m : ℕ) :=
  Family K (n+m) × Vec K m × Family K (n+m) × FullIn n m

def filtered (z : Data K n m) : Reply K (n+m) :=
  let d := z.2.2.2.1
  let y := z.2.2.2.2.2.2.1
  let H := z.2.2.1
  if complete H d.1 z.2.1 && Test.family H (catV (d.2.1 ∘ pick d.1) y) (stretch d.2.1 y)
  then shade H d z.2.2.2.2.1 z.2.2.2.2.2.1 y z.2.2.2.2.2.2.2
  else (z.1,0)

def filteredCode : Build K (@filtered K _ _ n m) (40000*(n+m+1)^2) := by
  let z := atom (.snd (X:=Family K (n+m)) (Y:=Vec K m × Family K (n+m) × FullIn n m)) (K:=K)
  let fr := z.proj₂.proj₁
  let d := z.proj₂.proj₂.proj₁
  let y := z.proj₂.proj₂.proj₂.proj₂.proj₂.proj₁
  let j := (pair fr (pair d.proj₁ z.proj₁)).seq completeCode
  let ok := (pair fr (pair ((pair d y).seq rowCode)
    ((pair d.proj₂.proj₁ y).seq stretchCode))).seq Test.familyCode
  apply Build.limit
  · exact branch (Reduce.both j ok) (z.proj₂.seq shadeCode) (pair (atom .fst) blank)
  · ring_nf
    repeat rw [max_eq_left (by omega)]
    omega

def note (A : Family K (n+m)) (d : Memo n) (w : Wt (n+m)) (h : Colors (n+m))
    (C E : ℝ) (x : Vec K m) : Reply K (n+m) :=
  let H := frame A d.1 x
  filtered (A,x,H,d,w,C,rates H d.2.1,
    rates (frame A (headV h) x) (changeColor (headV h) d.2.1 d.2.2.2 C E))

theorem note_eq (A : Family K (n+m)) (d : Memo n) (w : Wt (n+m)) (h : Colors (n+m))
    (C E : ℝ) (x : Vec K m) [Decidable (DenseGate A d x)] :
    note A d w h C E x = if DenseGate A d x then pivotNote A d w h C E x else (A,0) := by
  dsimp only [note,filtered,DenseGate,pivotNote]
  split <;> rename_i hh <;> simp only [Bool.and_eq_true,complete_iff,Test.family_iff] at hh
  · exact (ite_eq_left hh).symm
  · exact (ite_eq_right hh).symm

def noteCode (L : Glass K (n+m) t) :
    Build K (fun z : Bundle K n m =>
      note z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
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
      (g:=fun z D => filtered (z.1,z.2.2.2.2.2.2,D,z.2.1,z.2.2.1,z.2.2.2.2.1,rates D z.2.1.2.1,
        (rates (frame z.1 (headV z.2.2.2.1) z.2.2.2.2.2.2)
          (changeColor (headV z.2.2.2.1) z.2.1.2.1 z.2.1.2.2.2 z.2.2.2.2.1 z.2.2.2.2.2.1)))) fr
    exact (pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₂.proj₂.proj₂.proj₂.proj₂ (pair (atom .snd)
      (pair (atom .fst).proj₂.proj₁ (pair (atom .fst).proj₂.proj₂.proj₁
        (pair (atom .fst).proj₂.proj₂.proj₂.proj₂.proj₁
          (pair ((pair (atom .snd) (atom .fst).proj₂.proj₁.proj₂.proj₁).seq ratesCode)
            ((atom .fst).seq tt)))))))).seq filteredCode
  · ring_nf; omega

def dReply (q e : ℕ) (u : Written K n m l) (v : Vec (Word l) m) : Reply K (n+m) :=
  let x := u.1.2
  note x.1 u.2 x.2.1 x.2.2.1 (2^q*x.2.2.2) (2^e*x.2.2.2) (letter u.1.1 ∘ v)

def dReplyCode (T : Glass K (n+m) t) (q e : ℕ) :
    Build K (fun z : Written K n m l × Vec (Word l) m => dReply q e z.1 z.2)
      (61000*(n+m+1)^2+100*m*l+2*t+20*q+20*e) := by
  apply Build.limit
  · let h := atom (.fst (X:=Written K n m l) (Y:=Vec (Word l) m)) (K:=K)
    let v := (pair h.proj₁.proj₁ (atom .snd)).seq drawCode
    let x := h.proj₁.proj₂
    let z := x.proj₂.proj₂.proj₂
    exact (pair x.proj₁ (pair h.proj₂ (pair x.proj₂.proj₁
      (pair x.proj₂.proj₂.proj₁ (pair (rt (powerOfTwo q) z)
        (pair (rt (powerOfTwo e) z) v)))))).seq (noteCode T)
  · ring_nf; omega

def denseCall (T : Glass K (n+m) t) (p : Call K n l) (q e : ℕ) : Return K (n+m) l :=
  ((randomize (offerCode T)).link p).carry.link (randomize (dReplyCode T q e))

theorem denseCall_cost (T : Glass K (n+m) t) (p : Call K n l) (q e : ℕ) :
    (denseCall T p q e).cost ≤ p.cost+10*(n+m+1)*(l+1) := by
  simp only [denseCall,Jet.cost_link,Jet.cost_carry,cost_randomize]; ring_nf; omega

variable {s : Alphabet K l} {A : Family K (n+m)} {a h : Colors (n+m)}
  {w : Wt (n+m)} {ρ H L M : ℝ} {d : Memo n} {p : Call K n l}

set_option maxHeartbeats 480000 in
theorem dReply_ok (T : Glass K (n+m) t) (q : ℕ)
    (hs : Distinct s) (ht : m+m < 2^l) (ha : law A (pick a))
    (hd : found A w a h L (2^e*ρ) M d) (hr : 0 ≤ ρ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ ρ) (hm : 2^q*ρ*(2*n:ℝ) ≤ M) :
    (randomize (dReplyCode T q e)).Gives l ((s,A,w,h,ρ),d) (lastRisk n m)
      (61000*(n+m+1)^2+100*m*l+2*t+20*q+20*e)
      (fun u => Worked A w a h u (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ))) := by
  obtain ⟨D,hD,hh⟩ := hd
  apply randomize_ok
  have hn : (Fintype.card (Color (Fin n)) : ℝ) = 2*n := by
    simp only [Color,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hL := denseLiftChecked (h:=h) (w:=w) (C:=2^q*ρ) (v:=letter s) hs (by rw [word_card]; exact ht) ha hD hh
    (by positivity) (by positivity) hr hw (by rw [hn]; exact hm)
  apply hL.map
  rintro x ⟨hg,hx⟩
  classical
  unfold dReply
  dsimp only
  rw [note_eq,ite_eq_left hg]
  exact hx

def denseWork (n m l t q e : ℕ) := 65000*(n+m+1)^2+200*(n+m)*l+3*t+20*q+20*e


theorem denseCall_ok (T : Glass K (n+m) t) (q : ℕ)
    (hs : Distinct s) (ht : m+m < 2^l) (ha : Aim (law A) w a H) (hr : 0 ≤ ρ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ ρ) (hm : 2^q*ρ*(2*n:ℝ) ≤ M)
    (hp : ∀ D, Aim (law D) (headV (n:=n) (m:=m) w) (headV a) (H+m*ρ) →
      p.Gives l (s,D,headV w,headV h,ρ) b r
        (fun d => Success (law D) (headV w) (headV a) (headV h) d L (2^e*ρ) M)) :
    (denseCall T p q e).Gives l (s,A,w,h,ρ) (downRisk n m+b) (denseWork n m l t q e+r)
      (fun u => Worked A w a h u (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ))) := by
  have hf : ((randomize (offerCode T)).link p).Gives l (s,A,w,h,ρ) (firstRisk n m+b)
      (3000*(n+m+1)^2+100*(n+m)*l+t+r+7) (found A w a h L (2^e*ρ) M) := by
    apply (offer_ok T hs ha.live).link
    rintro y ⟨D,hD,rfl⟩
    exact (hp D (hD.aim ha hr hw)).weaken (fun d hd => ⟨D,hD,hd⟩) le_rfl le_rfl
  apply Jet.Gives.loosen (hf.carry.link (q:=randomize (dReplyCode T q e)) (b:=lastRisk n m)
    (s:=61000*(n+m+1)^2+100*m*l+2*t+20*q+20*e) ?_) _ _
  · rintro ⟨x,d⟩ ⟨hx,hd⟩
    change x = (s,A,w,h,ρ) at hx
    subst x
    exact dReply_ok T q hs ht ha.live hd hr hw hm
  · unfold denseWork; ring_nf; omega
  · unfold downRisk
    have := first_count n m
    have := last_count n m
    omega



variable {g : Gauge K} {B j : ℕ}

omit [DecidableEq K] in
theorem zeroDense (n : ℕ) (h : n*(j+g.loss+1) ≤ B) : DenseOK g j B (0 : Family K n) := by
  refine ⟨⟨0,⟨1,one_ne_zero,?_⟩,by omega⟩,
    ⟨1,one_ne_zero,g.mono (Nat.zero_le _) g.one,?_⟩⟩
  · intro f
    change g.short 0 (1 * (0 : Sq K n).det)
    cases n
    · rw [Matrix.det_isEmpty,mul_one]; exact g.one
    · rw [Matrix.det_zero,mul_zero]; exact g.zero _
  · intro i e
    rw [Matrix.zero_apply,mul_zero]
    exact g.zero _

/-- Singular projections are zero by the specified inverse convention. -/
theorem projectionSafe (h : DenseOK g j B A) {x : Vec K (n+m)} (hx : Letters g x j) :
    DenseOK g j B (Flag.quotient A x : Family K n) := by
  by_cases hd : (gross A x).det ≠ 0
  · exact h.down hx hd
  have hi := Matrix.nonsing_inv_apply_not_isUnit (gross A x)
    (by rw [not_not.mp hd]; simp)
  rw [Flag.quotient,Flag.normalize,hi,Matrix.zero_mul]
  obtain ⟨z,_,hz⟩ := h.frame
  apply zeroDense
  rw [Nat.add_mul] at hz
  omega

theorem denseOfferSafe (T : Glass K (n+m) t) {z : Message K (n+m) l}
    (h : DenseOK g j B z.2.1) (hs : Letters g (letter z.1) j)
    (v : (randomize (offerCode (l:=l) T)).Space) :
    DenseOK g j B ((randomize (offerCode T)).run z v).1.2.1 := by
  have he : ((randomize (offerCode T)).run z v).1 = (Flag.offer z v : Message K n l) :=
    ((offerCode T).spec (z,v)).1
  rw [he]
  exact projectionSafe h (hs.comp v)

theorem dReplySafe (q e : ℕ) {z : Message K (n+m) l}
    (h : DenseOK g j B z.2.1) (hs : Letters g (letter z.1) j)
    (d : Memo n) (v : Vec (Word l) m) : DenseOK g j B (dReply q e (z,d) v).1 := by
  classical
  dsimp only [dReply]
  rw [note_eq]
  split
  · next hd => exact h.up (hs.comp v) hd z.2.2.1 z.2.2.2.1 (2^q*z.2.2.2.2) (2^e*z.2.2.2.2)
  · exact h

end Local
end WLMI.Height
end

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

mirror_code WLMI.Height.Test.zeroCode
mirror_code WLMI.Height.Test.familyCode
mirror_code WLMI.Height.Local.blank
mirror_code WLMI.Height.Local.completeCode
mirror_code WLMI.Height.Local.filteredCode
mirror_code WLMI.Height.Local.noteCode
mirror_code WLMI.Height.Local.dReplyCode
mirror_code WLMI.Height.Local.denseCall
