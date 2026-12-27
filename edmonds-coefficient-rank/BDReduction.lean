import BDWatch
import BDDescent

/-!
# Reduction to a bounded support

A test is alive if it is nonzero somewhere on the indicated support.
For an adequate tuple, first change only its complement, keeping all
previously positive observations. If any low-degree zero becomes positive
we have found a strictly smaller support. Otherwise the local pivot
profile forces the same target to survive on a strictly smaller support.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

variable {F : Type} [Field F] {d n k h e : ℕ} {s : Budget d} {S : Finset (Fin n)}
  {D : Data d n F} {g f : Block d n F → F} {x z : Point n F}

lemma On.extend {i : Inc k n} (mem : ∀ a, i a ∈ S) (y : Point k F) :
    On S (extendPt i y) := by
  intro j out
  apply extendPt_out
  rintro ⟨a,rfl⟩
  exact out (mem a)

lemma On.add (ox : On S x) (oz : On S z) : On S (x+z) := by
  intro i miss
  rw [Pi.add_apply,ox i miss,oz i miss,add_zero]

lemma On.sub (ox : On S x) (oz : On S z) : On S (x-z) := by
  intro i miss
  rw [Pi.sub_apply,ox i miss,oz i miss,sub_zero]

lemma On.smul (ox : On S x) (t : F) : On S (t • x) := by
  intro i miss
  rw [Pi.smul_apply,ox i miss,smul_zero]

lemma On.erase (ox : On S x) {j : Fin n} (hz : x j = 0) : On (S.erase j) x := by
  intro i miss
  by_cases a : i = j
  · exact a.symm ▸ hz
  · exact ox i (fun hi => miss (Finset.mem_erase.mpr ⟨a,hi⟩))

lemma localized (i : Inc k n) (ok : Reg D z) (y : Point k F) :
    Hit D g (z + extendPt i y) ↔
      Hit (pull (change D z) i) (fun M => g (translated D z (embedMat i M))) y := by
  unfold Hit
  rw [ok.translate_iff]
  constructor
  · rintro ⟨good,ne⟩
    have u := (extend_reg _ _ _).mp good
    rw [ok.translate good,extend_resp _ _ u] at ne
    exact ⟨u,ne⟩
  · rintro ⟨good,ne⟩
    have u := (extend_reg _ _ _).mpr good
    refine ⟨u,?_⟩
    rwa [ok.translate u,extend_resp _ _ good]

lemma retains {i : Inc k n} (u : keeps s D z) (t : Test d) (ht : t ∈ s.2)
    (j : Inc t.arity k) (pos : t.Lit (pull D i) j) :
    t.Lit (pull (change D z) i) j :=
  (u ⟨⟨t,ht⟩,j.trans i⟩ pos).2

variable [Infinite F]

lemma vary_complement (s : Budget d) (deg : Fits h f) {w : Point n F} (a : Hit D f (z+w)) :
    ∃ t : F, keeps s D (t • z) ∧ Reg D (t • z) ∧ Hit D f (t • z + w) := by
  have k := ((keeps_along s D h).and (along_reg D)) 0 z 0
    (by simpa using And.intro (keeps_zero s D) (show Reg D 0 by simp))
  have b := deg.along D w z 1 (by simpa [add_comm] using a)
  obtain ⟨t,⟨u,v⟩,m⟩ := (k.and b).exists_good
  exact ⟨t,by simpa using u,by simpa using v,by rwa [add_comm]⟩

lemma shrink_done (deg : Fits h f) (i : Inc k n)
    (ok : Reg D z) (done : Done (observations d) h (pull (change D z) i))
    {y : Point k F} (a : Hit D f (z + extendPt i y)) :
    ∃ w : Point k F, (∃ b, w b = 0) ∧ Hit D f (z + extendPt i w) := by
  obtain ⟨L,E⟩ := (deg.translate D z).restrict i
  obtain ⟨good,nz⟩ := (localized i ok y).mp a
  rw [E] at nz
  obtain ⟨w,b,u,v⟩ := proper_substitution done L good nz
  exact ⟨w,b,(localized i ok w).mpr ⟨u,by rwa [E]⟩⟩

def Monitored (s : Budget d) (D : Data d n F) (g f : Block d n F → F) : Prop :=
  f = g ∨ ∃ a : Watch s n, ¬ a.lit D ∧ f = a.value D

def Alive (s : Budget d) (D : Data d n F) (g : Block d n F → F)
    (S : Finset (Fin n)) (e : ℕ) : Prop :=
  ∃ f, Monitored s D g f ∧ Fits e f ∧ ∃ x, On S x ∧ Hit D f x

theorem shrink_alive (alive : Alive s D g S e) (i : Inc k n) (pos : 0 < k)
    (mem : ∀ a, i a ∈ S) (adequate : Adequate (observations d) s h (pull D i))
    (le : e ≤ h) :
    ∃ T : Finset (Fin n), T ⊂ S ∧ ∃ b ≤ h, Alive s D g T b := by
  obtain ⟨r,mon,deg,w,ow,alive⟩ := alive
  let y := w ∘ i
  let z := w - extendPt i y
  have a : Hit D r (z + extendPt i y) := by simpa [z]
  obtain ⟨t,keep,ok,main⟩ := vary_complement s deg a
  have on : On S (t • z) := (ow.sub (On.extend mem y)).smul t
  have zero (j : Fin k) : (t • z) (i j) = 0 := by simp [z,y]
  by_contra cannot
  have stable : Stable s h (pull D i) (pull (change D (t • z)) i) := by
    intro p hp j
    refine ⟨retains keep p hp j,?_⟩
    intro low new
    by_contra old
    let b : Watch s n := ⟨⟨p,hp⟩,j.trans i⟩
    let q : Fin k := ⟨0,pos⟩
    apply cannot
    exact ⟨_,Finset.erase_ssubset (mem q),b.deg,low,b.value D,
      Or.inr ⟨b,old,rfl⟩,b.fits D,_,on.erase (zero q),ok,new⟩
  obtain ⟨v,⟨q,vq⟩,hit⟩ := shrink_done (deg.up le) i ok (adequate _ stable) main
  have miss : (t • z + extendPt i v) (i q) = 0 := by rw [Pi.add_apply,zero,extendPt_at,vq,add_zero]
  exact cannot ⟨_,Finset.erase_ssubset (mem q),e,le,r,mon,deg,_,
    (on.add (On.extend mem v)).erase miss,hit⟩

def Covers (s : Budget d) (base L : ℕ) : Prop :=
  ∀ {F : Type} [Field F] [Infinite F] {n : ℕ}, ∀ (D : Data d n F) (S : Finset (Fin n)),
    L ≤ S.card → ∃ (k h : ℕ) (i : Inc k n), 0 < k ∧ (∀ a, i a ∈ S) ∧
      base ≤ h ∧ Adequate (observations d) s h (pull D i)

theorem cover_exists (d base : ℕ) : ∃ (s : Budget d) (L : ℕ), Covers s base L :=
  collectionOn (observations d) base

theorem small_alive {base L : ℕ} (cover : Covers s base L) (deg : Fits base g)
    (a : Hit D g x) :
    ∃ T : Finset (Fin n), T.card < L ∧ ∃ e, Alive s D g T e :=
  descent D (observations d) s base L (Alive s D g) (cover D)
    (fun _ _ b _ _ i pos mem _ ad le => shrink_alive b i pos mem ad le)
    ⟨g,Or.inl rfl,deg,x,by simp [On],a⟩

end BoundedRank
