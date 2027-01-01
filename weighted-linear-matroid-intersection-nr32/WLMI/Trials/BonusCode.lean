import WLMI.Trials.DummyCount
import WLMI.Pairs.OfferCost

/-! # Common bases of the padded instance -/
noncomputable section
namespace WLMI.Dummy
open Finset LV Function
variable {K : Type} [Field K] {r n m : ℕ}
variable {D F : Tab K r n} {w : Wt n} {x : Points r} {i j : Fin r}

abbrev Pairs (r : ℕ) := 4*r*(12*12)
abbrev extra (r : ℕ) := r+Pairs r
abbrev size (r n : ℕ) := n+extra r

theorem size_le (hn : r ≤ n) : size r n ≤ 578*n := by unfold size extra Pairs; omega
theorem size_ge (r n : ℕ) : r ≤ size r n := by unfold size extra; omega

def slot (r : ℕ) (e : Fin n) : Fin (size r n) := Fin.castAdd (extra r) e
def ident (n : ℕ) (i : Fin r) : Fin (size r n) :=
  Fin.natAdd n (Fin.castAdd (Pairs r) i)
def coord (n : ℕ) (u : Fin (4*r)) (a b : Fin 12) : Fin (size r n) :=
  Fin.natAdd n (Fin.natAdd r (finProdFinEquiv (u,finProdFinEquiv (a,b))))

def idx (left : Bool) (t : Fin (Pairs r)) : Fin (4*r) × Fin 12 :=
  let z := (finProdFinEquiv (m := 4*r) (n := 12*12)).symm t
  let v := (finProdFinEquiv (m := 12) (n := 12)).symm z.2
  (z.1,if left then v.1 else v.2)

def side (left : Bool) (x : Points r) (D : Tab K r n) : Tab K r (size r n) :=
  fun i e => match finSumFinEquiv.symm e with
  | .inl a => D i a
  | .inr a => match finSumFinEquiv.symm a with
    | .inl j => if i = j then 1 else 0
    | .inr t => vector K (x (idx left t).1 (idx left t).2) i

def weight (r : ℕ) (w : Wt n) : Wt (size r n) :=
  fun e => match finSumFinEquiv.symm e with
  | .inl a => w a
  | .inr _ => 0

def realCol (e : Fin (size r n)) : Option (Fin n) :=
  match finSumFinEquiv.symm e with
  | .inl a => some a
  | .inr _ => none

def trim (a : Lab r (size r n)) : Lab r n := fun i => (a i).bind realCol

variable {t : Bool} {a : Lab r (size r n)} {A : Tab K r (size r n)}
  {S : Pair K r (size r n)}

@[simp] theorem ident_coord (t : Bool) (x : Points r) (D : Tab K r n) :
    Reduce.Coordinates (side t x D) (ident n) := by
  intro i j; simp [side,ident]

@[simp] theorem side_slot (e : Fin n) : side t x D i (slot r e) = D i e := by
  simp [side,slot]

@[simp] theorem weight_slot (e : Fin n) : weight r w (slot r e) = w e := by simp [weight,slot]

@[simp] theorem weight_coord (u : Fin (4*r)) (a b : Fin 12) :
    weight r w (coord n u a b) = 0 := by simp [weight,coord]

@[simp] theorem side_left (u : Fin (4*r)) (a b : Fin 12) :
    side true x D i (coord n u a b) = vector K (x u a) i := by
  simp [side,coord,idx]

@[simp] theorem side_right (u : Fin (4*r)) (a b : Fin 12) :
    side false x D i (coord n u a b) = vector K (x u b) i := by
  simp [side,coord,idx]

theorem trim_eq {e : Fin n} : trim a i = some e ↔ a i = some (slot r e) := by
  unfold trim
  cases a i with
  | none => simp
  | some z =>
    obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective z
    cases v <;> simp [realCol,slot]
    intro h; have := congrArg Fin.val h; simp at this; omega

theorem coord_hit (h : Hits K x) (hv : Valid (side true x D) (side false x F) S)
    (hf : (picked S.1.2).card = r) (i j : Fin r) :
    ∃ u a b, Arc S i j (coord n u a b) := by
  have nz {G : Tab K r n} {t A a} (ha : Basic A a) (he : Offer.full a)
      (hr : Represents (side t x G) A) (i : Fin r) :
      Reduce.rows (ident n) A i ≠ 0 := by
    obtain ⟨f,hf⟩ := Offer.filled he
    have hh := Reduce.rows_exact hr (ident_coord _ _ _) (f i) i
    intro hz
    rw [ha _ _ (hf i) i] at hh
    simp [MM.mul,hz] at hh
  obtain ⟨u,a,b,hu,hv'⟩ := hit h (nz hv.ba ((Offer.full_iff hv.ba).mpr hf) hv.left i)
    (nz hv.bb ((Offer.full_iff hv.bb).mpr (hv.same ▸ hf)) hv.right j)
  refine ⟨u,a,b,?_,?_⟩
  · rw [← Reduce.rows_exact hv.left (ident_coord _ _ _)]
    simpa only [MM.mul,side_left,dotProduct] using hu
  · rw [← Reduce.rows_exact hv.right (ident_coord _ _ _)]
    simpa only [MM.mul,side_right,dotProduct] using hv'

end WLMI.Dummy
end

/-! # Removing the dummy labels, and ruling out false positives -/
noncomputable section
namespace WLMI.Dummy
open Finset LV Function
variable {K : Type} [Field K] {r n m : ℕ}
variable {D F : Tab K r n} {w : Wt n} {x : Points r} {i j : Fin r}
variable {t : Bool} {a : Lab r (size r n)} {A : Tab K r (size r n)}
  {S : Pair K r (size r n)} {z : Prices r} {s : Finset (Fin n)} {g : ℕ}
open Layer

def thin (S : Pair K r (size r n)) : Pair K r n :=
  ((fun i e => S.1.1 i (slot r e),trim S.1.2),
    (fun i e => S.2.1 i (slot r e),trim S.2.2))

theorem trim_basic (h : Basic A a) : Basic (fun i e => A i (slot r e)) (trim a) :=
  fun i _ hi => h i _ (trim_eq.mp hi)

theorem trim_score (h : Basic A a) (w : Wt n) :
    wt w (picked (trim a)) = wt (weight r w) (picked a) := by
  rw [wt,wt,← (trim_basic h).total,← h.total,total,total]
  congr 1; funext i
  dsimp only [trim]
  cases a i with
  | none => rfl
  | some z =>
    obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective z
    cases v <;> simp [realCol,weight]

theorem trim_rep (h : Represents (side t x D) A) :
    Represents D (fun i e => A i (slot r e)) := by
  intro J _ f c; simpa using h J (fun i => slot r (f i)) c

theorem trim_valid (h : Valid (side true x D) (side false x F) S) :
    Valid D F (thin S) := by
  refine ⟨trim_rep h.left,trim_rep h.right,trim_basic h.ba,trim_basic h.bb,?_⟩
  ext e
  simp only [thin,mem_picked,trim_eq]
  exact (mem_picked.symm.trans ((show slot r e ∈ picked S.1.2 ↔ slot r e ∈ picked S.2.2
    by rw [h.same]).trans mem_picked))

def Floor (z : Prices r) (b : ℝ) := ∀ i j, b ≤ z.1 i + z.2 j

theorem upper {P : Pair K r n} (h : Reduce.PricesOK P w z) (hf : Floor z 0)
    (hs : Common P.1.1 P.2.1 s) : wt w s ≤ value z.1 z.2 := by
  by_cases hr : r = 0
  · subst r
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs.1.card_le)
    simp [he,wt,value,score]
  have hn : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,Nat.pos_of_ne_zero hr⟩,mem_univ _⟩
  obtain ⟨u,_,hu⟩ := exists_min_image univ z.1 hn
  obtain ⟨v,_,hv⟩ := exists_min_image univ z.2 hn
  let l := z.1 u
  let m := z.2 v
  obtain ⟨f,ha,ha'⟩ := hs.1.support
  obtain ⟨g,hb,hb'⟩ := hs.2.support
  have hc : (s.card:ℝ) * (l+m) ≤ r*(l+m) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs.1.card_le) (hf u v)
  have hd := excess_le (x := z.1) (l := l) (fun i => hu _ (mem_univ i)) ha
  have he := excess_le (x := z.2) (l := m) (fun i => hv _ (mem_univ i)) hb
  rw [wt_offset s w l m]
  apply le_trans (add_le_add (sum_le_sum fun e _ => show w e.val - (l+m) ≤
    (z.1 (f e) - l)+(z.2 (g e) - m) by linarith [h _ _ _ ⟨ha' e,hb' e⟩]) hc)
  rw [sum_add_distrib]
  apply le_trans (add_le_add (add_le_add hd he) le_rfl)
  simp only [Excess,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold value score
  linarith

theorem floor_of_hits {u : Wt (size r n)} {ε b : ℝ}
    (hh : Hits K x) (hc : Offer.Credible (side true x D) (side false x F) u ε S z)
    (hb : ∀ i j k, b ≤ u (coord n i j k) - ε) : Floor z b := by
  intro i j
  obtain ⟨v,f,g,ha⟩ := coord_hit hh hc.valid hc.size i j
  exact (hb v f g).trans (hc.bound _ _ _ ha)

theorem exact_free (hc : Offer.Credible (side true x D) (side false x F) (weight r w) 0 S z)
    (hf : Floor z 0) : FreeBest D F w (picked (trim S.1.2)) := by
  have hv := trim_valid hc.valid
  refine ⟨hv.common,fun t ht => ?_⟩
  rw [trim_score hc.valid.ba]
  apply le_trans _ hc.equal
  refine upper (P := thin S) ?_ hf (hv.transport ht)
  intro i j e h
  simpa [Offer.discounted] using hc.bound i j (slot r e) h

end WLMI.Dummy
end

/-! # Cardinality first by a bonus larger than the total possible variation -/
noncomputable section
namespace WLMI.Dummy
open Finset LV Function
variable {K : Type} [Field K] {r n m : ℕ}
variable {D F : Tab K r n} {w : Wt n} {x : Points r} {i j : Fin r}
open Layer

def extent (w : Wt n) := 1 + peak w + peak (fun i => 0 - w i)
def bonus (r : ℕ) (w : Wt n) := (2*(r:ℝ)+1)*extent w
def favor (r : ℕ) (w : Wt n) : Wt n := fun i => w i + bonus r w
def scale (r : ℕ) (w : Wt n) := extent w + bonus r w
def objective (r : ℕ) (a : Bool) (w : Wt n) := if a then favor r w else w

theorem extent_ge (w : Wt n) : 1 ≤ extent w := by
  unfold extent; linarith [Cert.peak_nonneg w,Cert.peak_nonneg (fun i => 0-w i)]

theorem extent_bounds (w : Wt n) : Within (extent w) w := by
  intro i
  unfold extent
  have ha := peak_ge w i
  have hb := peak_ge (fun j => 0-w j) i
  constructor <;> linarith [Cert.peak_nonneg w,Cert.peak_nonneg (fun j => 0-w j)]

theorem bonus_pos (r : ℕ) (w : Wt n) : 0 < bonus r w := by
  have : 0 < extent w := by linarith [extent_ge w]
  unfold bonus; positivity

theorem vary {s : Finset (Fin n)} (h : s.card ≤ r) (w : Wt n) :
    -(r:ℝ)*extent w ≤ wt w s ∧ wt w s ≤ r*extent w := by
  have h₁ := sum_le_sum (s := s) (fun i _ => (extent_bounds w i).1)
  have h₂ := sum_le_sum (s := s) (fun i _ => (extent_bounds w i).2)
  have h₃ := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (s.card:ℝ) ≤ r)
    (by linarith [extent_ge w] : 0 ≤ extent w)
  simp only [sum_const,nsmul_eq_mul] at h₁ h₂
  unfold wt; constructor <;> linarith

theorem favor_eq (s : Finset (Fin n)) (r : ℕ) (w : Wt n) :
    wt (favor r w) s = wt w s + s.card*bonus r w := by
  simp [favor,wt,sum_add_distrib]

theorem largest {s : Finset (Fin n)} (h : FreeBest D F (favor r w) s) :
    Largest D F w s := by
  refine ⟨⟨h.1,fun t ht he => ?_⟩,fun t ht => ?_⟩
  · have hu := h.2 t ht
    rw [favor_eq,favor_eq,he] at hu
    exact le_of_add_le_add_right hu
  · by_contra! he
    have hu := h.2 t ht
    rw [favor_eq,favor_eq] at hu
    have ha := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show s.card+1 ≤ t.card from he) : (s.card:ℝ)+1 ≤ t.card)
      (bonus_pos r w).le
    have hb := (vary h.1.1.card_le w).2
    have hc := (vary ht.1.card_le w).1
    have hd : 2*r*extent w < bonus r w := by unfold bonus; linarith [extent_ge w]
    linarith

variable {a b : Lab r n} {g : ℕ}

end WLMI.Dummy
end

/-! # Generating and removing the dummy columns in the costed language -/
noncomputable section
namespace WLMI.Dummy
open Finset LV Function
variable {K : Type} [Field K] {r n m : ℕ}
open Model Model.Build Layer
variable [DecidableEq K] {X : Type} {d c : ℕ}

def indexCode (t : Bool) : Build K (idx (r := r) t) 12 := by
  apply Build.limit
  cases t
  · exact pair (atom .quotient) ((atom .rem).seq (atom .rem))
  · exact pair (atom .quotient) ((atom .rem).seq (atom .quotient))
  · decide

abbrev DCell (r : ℕ) := Points r × Fin r × Fin (extra r)
def atExtra (t : Bool) (p : DCell r) : K :=
  match finSumFinEquiv.symm p.2.2 with
  | .inl j => if p.2.1 = j then 1 else 0
  | .inr e => vector K (p.1 (idx t e).1 (idx t e).2) p.2.1

def extraCode (t : Bool) :
    Build K (fun p : DCell r => atExtra (K:=K) t p) 100 := by
  apply Build.limit
  · refine' (casesS (K := K)
      (p := fun z : DCell r => (finSumFinEquiv (m := r) (n := Pairs r)).symm z.2.2)
      (f := fun z j => if z.2.1 = j then 1 else (0:K))
      (g := fun z e => vector K (z.1 (idx t e).1 (idx t e).2) z.2.1) _ _ _).equal _
    rotate_left 3
    · exact (atom .snd).proj₂.seq (atom .separate)
    · apply Build.cond
      · scalar
      · exact atom .kone
      · exact atom .kzero
    · apply branch
      · exact Build.read (Build.read
          (Build.read (atom .fst).proj₁ ((atom .snd).seq (indexCode t)).proj₁)
          ((atom .snd).seq (indexCode t)).proj₂) (atom .fst).proj₂.proj₁
      · exact atom .kone
      · exact atom .kzero
    · intro z; unfold atExtra
      cases (finSumFinEquiv (m := r) (n := Pairs r)).symm z.2.2 <;> rfl
  · decide

abbrev Cell (K : Type) (r n : ℕ) := ((Points r × Tab K r n) × Fin r) × Fin (size r n)

def sideCode (t : Bool) : Build K (fun z : Points r × Tab K r n => side t z.1 z.2)
    (1+r*(4+size r n*150)) := by
  apply Build.limit
  · apply table; apply table
    refine' (casesS (K := K)
      (p := fun z : Cell K r n => (finSumFinEquiv (m := n) (n := extra r)).symm z.2)
      (f := fun z e => z.1.1.2 z.1.2 e)
      (g := fun z e => atExtra (K := K) t (z.1.1.1,z.1.2,e)) _ _ _).equal _
    rotate_left 3
    · exact (atom .snd).seq (atom .separate)
    · scalar
    · apply Build.seq (q := extraCode t)
        (f := fun z : Cell K r n × Fin (extra r) => (z.1.1.1.1,z.1.1.2,z.2))
      scalar
    · intro z; unfold side
      cases (finSumFinEquiv (m := n) (n := extra r)).symm z.2 <;> rfl
  · norm_num; ring_nf; omega

def colCode : Build K (@realCol r n) 12 := by
  apply Build.limit
  · refine' (casesS (K := K)
      (p := fun z : Fin (size r n) => (finSumFinEquiv (m := n) (n := extra r)).symm z)
      (f := fun _ e => Option.some e) (g := fun _ _ => none)
      (atom .separate) (Build.some (atom .snd)) (atom .nil)).equal _
    intro z; unfold realCol
    cases (finSumFinEquiv (m := n) (n := extra r)).symm z <;> rfl
  · decide

def trimCode : Build K (@trim r n) (1+r*50) := by
  apply Build.limit
  · apply table
    apply Build.equal (f := fun z : Lab r (size r n) × Fin r => ((z.1 z.2).map realCol).join)
    · exact Build.join (mapO (Build.read (atom .fst) (atom .snd)) ((atom .snd).seq colCode))
    · intro z; dsimp only [trim]; cases z.1 z.2 <;> rfl
  · norm_num; omega

def weightCode (r : ℕ) : Build K (@weight n r) (1+50*size r n) := by
  apply Build.limit
  · apply table
    apply Build.equal (f := fun z : Wt n × Fin (size r n) =>
      ((realCol z.2).map z.1).getD 0)
    · exact getD (mapO ((atom .snd).seq colCode) (Build.read (atom .fst).proj₁ (atom .snd)))
        (atom .zero)
    · intro z; unfold weight realCol
      cases (finSumFinEquiv (m := n) (n := extra r)).symm z.2 <;> rfl
  · norm_num; ring_nf; omega

end WLMI.Dummy
end

/-! # Constructing the scaled instance from the original input and random points -/
noncomputable section
namespace WLMI.Dummy
open Finset LV Function
variable {K : Type} [Field K] {r n m : ℕ}
open Model Model.Build Layer
variable [DecidableEq K] {X : Type} {d c : ℕ}

def extentCode : Build K (@extent n) (40+n*130) := by
  apply Build.limit
  · exact radd (radd (atom .one) peakCode)
      ((table (rsub (atom .zero) (Build.read (atom .fst) (atom .snd)))).seq peakCode)
  · ring_nf; omega

def multiple (r : ℕ) : Build K (fun x : ℝ => (2*r+1)*x) (30+30*r) := by
  apply Build.limit
  · apply Build.equal (f := fun x : ℝ => sumRange (fun _ : Fin (r+r+1) => x))
    · unfold sumRange
      apply Build.fold <;> scalar
    · intro x
      rw [sumRange_eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring
  · ring_nf; omega

def bonusCode (r : ℕ) : Build K (@bonus n r) (70+n*130+30*r) := by
  apply Build.limit
  · exact extentCode.seq (multiple r)
  · ring_nf; omega

def scaleCode (r : ℕ) : Build K (@scale n r) (130+n*260+30*r) := by
  apply Build.limit
  · exact radd extentCode (bonusCode r)
  · omega

def objectiveCode (r : ℕ) (t : Bool) : Build K (@objective n r t) (100+n*160+30*r) := by
  cases t
  · exact (atom .copy).limit (by omega)
  apply Build.limit
  · apply share (f := bonus r) (g := fun x y i => x i + y)
    · exact bonusCode _
    · apply table; scalar
  · ring_nf; omega

abbrev In (K : Type) (r n : ℕ) := Input K r n × Points r

def prepare (t : Bool) (u : In K r n) : Signed K r (size r n) :=
  (scale r u.1.2.2,side true u.2 u.1.1,side false u.2 u.1.2.1,
    weight r (objective r t u.1.2.2))

def prepFee (r n : ℕ) := 400+500*size r n+100*r+r*size r n*300

def prepareCode (t : Bool) : Build K (fun u : In K r n => prepare t u) (prepFee r n) := by
  apply Build.limit
  · exact pair ((atom .fst).proj₂.proj₂.seq (scaleCode r))
      (pair ((pair (atom .snd) (atom .fst).proj₁).seq (sideCode true))
        (pair ((pair (atom .snd) (atom .fst).proj₂.proj₁).seq (sideCode false))
         (((atom .fst).proj₂.proj₂.seq (objectiveCode r t)).seq (weightCode r))))
  · unfold prepFee size extra Pairs
    ring_nf; omega

def maskSource (r : ℕ) : Source (Points r) := .array (4*r) (bits r 12)

theorem mask_fee (r : ℕ) : (maskSource r).cost ≤ 1+250*r+200*r*r := by
  simp only [maskSource,bits,Source.cost]; ring_nf; omega

end WLMI.Dummy
end
