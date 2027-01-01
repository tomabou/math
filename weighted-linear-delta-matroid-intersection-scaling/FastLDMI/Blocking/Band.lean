import FastLDMI.Blocking.Capsule

/-!
The local record levels, including their endpoint bounds. A slot with
a non-simple word comes from a strictly earlier shell and satisfies
the extra two-unit margin for the high sweep.
-/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


def base (F : Frozen T I R K) (d : ℕ) (x : V T I R) : ℤ := by
  classical exact if Aux x then F.level d x else F.level d x - 2

theorem base_tip (F : Frozen T I R K) (d : ℕ) (a : R) :
    base F d (tip a) = F.level d (tip a) := by
  classical exact if_pos ⟨a,rfl⟩

theorem base_snd (F : Frozen T I R K) (d : ℕ) (b : I) :
    base F d (snd b) = F.level d (snd b) - 2 := by
  classical exact if_neg (by simp [Aux,snd,tip])

variable [Fintype T] [Fintype I] [Fintype R]

def Bottom (F : Frozen T I R K) (d : ℕ) (H : Finset (V T I R)) (p : ℤ) :=
  (H = Finset.univ ∧ p = 0) ∨
    ExistsCut F H ∧ ∃ a, splits H a ∧ p = F.level d (tip a)

variable [Field K] {M : Mat (Axes T I) K}

variable {u : Family T I R K}

variable {L : Packet T I R K} {e : Voucher T I R K} {p : ℤ}

theorem Focus.left_level (f : Focus M F d P H) (m : x ∈ blocks F P H) (n : leftOf x ∈ H) :
    F.level d (leftOf x) = 2*F.atCut d H - base F d x := by
  rcases (blocks_mem.mp m).2.1.elim with ⟨i,rfl⟩|⟨j,rfl⟩
  · have k := f.pair (b := i) n ((f.real _).mpr (blocks_real.mp m).2)
    rw [base_snd]
    change F.level d (fst i) = _
    omega
  obtain ⟨_,a,b⟩ := blocks_tip.mp m
  have k := f.aux n b a
  rw [base_tip]
  change F.level d (bud j) = _
  omega

theorem Honest.label (h : Honest P u x e) (r : Rows M F d P u)
    (q : Awake P x) (m : Right x) (w : Word.decode e.2.1 i ≠ 0) :
    i ∈ pocket P x ∧ F.level d i = base F d x + 2*e.1 := by
  have a := (h.direction.ne _).mp w
  refine ⟨r.supports q _ _ a,?_⟩
  rw [r.location q _ _ a]
  rcases m.elim with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [shifted_plain _ _ _ _ (by simp [Aux,snd,tip]),base_snd]
    have eq := h.weight_eq
    rw [weight_real q] at eq
    have p := h.positive
    split at eq <;> omega
  rw [base_tip,shifted_tip,h.weight_eq]

theorem Focus.delay (f : Focus M F d P H) (m : tip a ∈ blocks F P H)
    (h : Honest P u (tip a) e) (r : Rows M F d P u) :
    base F d (tip a) + 2*(e.1:ℤ) + base F d (tip a) + 2 ≤ 2*F.atCut d H := by
  obtain ⟨k,b,c⟩ := blocks_tip.mp m
  have z : ¬ClearAt P (tip a) := by
    intro g
    have le := card_le_card h.subset
    rw [crew_tip g,card_empty,h.count] at le
    exact h.positive.not_ge le
  obtain ⟨a',w⟩ := f.exposed c z
  have lo := cut_order f.valid a' (f.lower k z)
  obtain ⟨i,q⟩ := h.nonzero
  obtain ⟨n,p⟩ := h.label r c ⟨_,rfl⟩ q
  obtain ⟨C,hC,g⟩ := a'
  rw [← g] at n w
  have u := (f.valid.span C hC a w).2.2 i n
  rw [p,g,← base_tip] at u
  omega

theorem Focus.interval (f : Focus M F d P H) (z : Bottom F d H p)
    (m : x ∈ blocks F P H) (c : Offers d P u x L)
    (r : Rows M F d P u) (h : 0 < peak L) (dp : 0 < d) :
    p ≤ base F d x ∧ base F d x + 2*(peak L:ℤ) ≤ 2*F.atCut d H - p := by
  obtain ⟨e,t,y⟩ := peak_mem h
  obtain ⟨k,a,b,w⟩ := blocks_mem.mp m
  rcases a.elim with ⟨i,rfl⟩|⟨j,rfl⟩
  · have small := c.size
    rw [crew_real w,card_singleton] at small
    have pl := (f.node.real f.valid i).mpr k
    have u := f.pair pl ((f.real i).mpr w)
    rw [base_snd]
    rcases z with ⟨rfl,rfl⟩|⟨⟨C,mc,rfl⟩,j',sp,rfl⟩
    · have clear : Clear F.cuts (fst i) := by
        intro e d g
        have a : ExistsCut F e.1 := ⟨_,d,rfl⟩
        exact (f.real i).mpr w _ (f.ready _ a (ssubset_univ_iff.mpr (a.ne f.valid))) g
      have z := f.grade.root_real clear
      rw [root_time f.valid]
      omega
    have v := (f.valid.span _ mc _ sp).2.2
    have := (v _ pl).2
    have := (v _ k).2
    omega
  have u := f.delay m (c.valid _ t) r
  rw [y] at u
  have low : p ≤ base F d (tip j) := by
    rw [base_tip]
    rcases z with ⟨_,rfl⟩|⟨⟨C,mc,rfl⟩,j',sp,rfl⟩
    · exact (f.grade.auxiliary j (mem_tip.mp b)).2.1
    exact ((f.valid.span C mc _ sp).2.2 _ k).1
  omega

theorem Focus.positive (f : Focus M F d P H) {B : Stock T I R K} (m : x ∈ blocks F P H)
    (a : 0 < peak (packets d B x)) : 0 < d := by
  rcases (blocks_mem.mp m).2.1.elim with ⟨i,rfl⟩|⟨j,rfl⟩
  · by_contra! h
    have e : d = 0 := by omega
    simp [packets,snd,direct,e,peak] at a
  obtain ⟨e,k,_⟩ := f.valid.retained _ (blocks_tip.mp m).2.1
  have v : ExistsCut F e.1 := ⟨_,k,rfl⟩
  have := v.depth f.valid
  omega

theorem Focus.bottom_level (f : Focus M F d P H) (w : Bottom F d H p) (m : x ∈ dais H t) :
    F.level d x = p := by
  rcases w with ⟨rfl,rfl⟩|⟨b,a,k,rfl⟩
  · rw [root_dais] at m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact f.valid.root_level _
  rw [split_dais f b k,mem_singleton] at m
  rw [m]

theorem Focus.base_eq (_f : Focus M F d P H) (h : ExistsCut F H) (w : splits H a) :
    Bottom F d H (F.level d (tip a)) := .inr ⟨h,a,w,rfl⟩

end
end FastLDMI.Blocking.Regions
