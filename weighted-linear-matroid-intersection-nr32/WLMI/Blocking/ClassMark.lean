import WLMI.Recursion.SkinTools

/-! # Ordering the two colors and counting a prefix -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build WLMI.Flag WLMI.Ordering
variable {K X : Type} [Field K] [DecidableEq K] {n m r a b t h l J : ℕ}

abbrev Hue (n : ℕ) := Color (Fin n)
abbrev Paints (n : ℕ) := Price n × Price n
abbrev ListOf (n : ℕ) := Fin (n+n) → Hue n

def colors (n : ℕ) : Fin (n+n) ≃ Hue n := ⟨untag,tag,tag_read,read_tag⟩

def cmp : Comparator K (Paints n) (Lex (ℝ × ℝ)) (n+n) where
  value z i := toLex (z.1 (untag i),z.2 (untag i))
  code := by
    apply Build.limit
    · simp only [Prod.Lex.le_iff,ofLex_toLex]
      refine' (branch (K:=K) (p:=fun v : Paints n × Fin (n+n) × Fin (n+n) =>
          decide (v.1.1 (untag v.2.1) < v.1.1 (untag v.2.2)))
        (f:=fun _ => true)
        (g:=fun v => decide (v.1.1 (untag v.2.1) = v.1.1 (untag v.2.2)) &&
          decide (v.1.2 (untag v.2.1) ≤ v.1.2 (untag v.2.2))) _ _ _).equal _
      rotate_left 3
      · chrom
      · exact atom .yes
      · chrom
      · intro z; apply Bool.eq_iff_iff.mpr; split <;> simp_all
    · norm_num

def order (K : Type) [Field K] [DecidableEq K] (hn : 0 < n) (z : Paints n) : ListOf n :=
  untag ∘ sort (cmp (K:=K)) (show 0 < n+n by omega) z

variable (K : Type) [Field K] [DecidableEq K] (hn : 0 < n)

theorem bij (z : Paints n) : Bijective (order K hn z) :=
  (colors n).bijective.comp (bijective _ _ _)

theorem mono (z : Paints n) {i j : Fin (n+n)} (hij : i ≤ j) :
    precedes z.1 z.2 (order K hn z i) (order K hn z j) :=
  Prod.Lex.le_iff.mp (sorted (cmp (K:=K)) (by omega) z hij)

def orderCode :
    Build K (order K hn) (5000*(n+1)*(levels (n+n)+1)) := by
  apply Build.limit
  · apply Build.seq (p:=sortCode cmp (by omega : 0 < n+n))
      (g:=fun z => untag ∘ z)
    apply table; simp only [comp_apply]; chrom
  · ring_nf; omega

theorem pref (z : Paints n) (P : Hue n → Prop) [DecidablePred P]
    (h : ∀ i j, precedes z.1 z.2 i j → P j → P i) (e : Fin (n+n)) :
    P (order K hn z e) ↔ e.val < #(univ.filter P) := by
  have he : #(univ.filter fun j => P (order K hn z j)) = #(univ.filter P) := by
    rw [card_filter,card_filter]
    exact Equiv.sum_comp (Equiv.ofBijective _ (bij K hn z)) (fun j => if P j then 1 else 0)
  rw [← he]
  exact Bisect.count_iff _ (fun i j hij => h _ _ (mono K hn z hij)) _

end WLMI.Far
end

/-! # Lexicographic ranks using one sort, one pass, and binary searches -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build WLMI.Flag WLMI.Ordering
variable {K X : Type} [Field K] [DecidableEq K] {n m r a b t h l J : ℕ}

def upto (n : ℕ) := produce (fun x : ℝ => (x,x+1)) (n+1) 0

theorem produce_real (x : ℝ) (i : Fin n) :
    produce (fun x : ℝ => (x,x+1)) n x i = x+(i.val:ℝ) := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [produce]
    · simp [produce,ih]; ring

def uptoCode (n : ℕ) : Build K (fun _ : X => upto n) (100*(n+1)) := by
  apply Build.limit
  · exact emit (g:=fun _ x => (x,x+1)) _ (atom .zero)
      (pair (atom .snd) (radd (atom .snd) (atom .one)))
  · ring_nf; omega

def turnReal (v : Wt (n+1)) (a : ℕ) := ((MM.inside (n+1) a).map v).getD 0

theorem upto_eq (ha : a ≤ n) : turnReal (upto n) a = a := by
  simp [turnReal,MM.inside,ha,upto,produce_real]

def turnCode (n : ℕ) :
    Build K (fun z : Wt (n+1) × ℕ => turnReal z.1 z.2) 30 := by
  apply Build.limit
  · unfold turnReal
    apply getD
    · apply mapO
      · exact (atom .snd).seq (atom (.inside _))
      · chrom
    · exact atom .zero
  · decide

abbrev Bin (n : ℕ) := ListOf n × Paints n × Hue n
def prev (v : Bin n) (j : Fin (n+n)) :=
  if v.2.1.1 (v.1 j) < v.2.1.1 v.2.2 then true else
    decide (v.2.1.1 (v.1 j) = v.2.1.1 v.2.2) && decide (v.2.1.2 (v.1 j) ≤ v.2.1.2 v.2.2)

def prevCode : Build K (fun z : Bin n × Fin (n+n) => prev z.1 z.2) 1000 := by
  apply Build.limit
  · unfold prev; chrom
  · norm_num

theorem prev_eq (z : Bin n) (j) : prev z j = true ↔ precedes z.2.1.1 z.2.1.2 (z.1 j) z.2.2 := by
  unfold prev precedes; split <;> simp [*]

def place (z : Bin n) := Bisect.lower (prev z) (levels (n+n))

theorem place_eq (K : Type) [Field K] [DecidableEq K] (hn : 0 < n) (z : Paints n) (e : Hue n) :
    turnReal (upto (n+n)) (place (order K hn z,z,e)) = lex z.1 z.2 e := by
  let P := fun i => precedes z.1 z.2 i e
  classical
  have h : #(univ.filter P) ≤ n+n := (card_le_univ _).trans_eq (by simp [Color,mul_two])
  have hp : place (order K hn z,z,e) = #(univ.filter P) := by
    apply Bisect.lower_ok h _ (Nat.le_pow_clog (by decide) _)
    intro i; rw [prev_eq]
    exact pref K hn z P (by unfold P precedes; grind) i
  rw [hp,upto_eq h,lex_eq]
  congr 2
  ext; rw [mem_filter,mem_filter]; rfl

def lexCode (hn : 0 < n) : Build K (fun z : Paints n => lex z.1 z.2)
    (50000*(n+1)*(levels (n+n)+1)) := by
  let p := Bisect.code (F:=@prev n) (K:=K) prevCode (levels (n+n))
  apply Build.limit
  · refine' (Build.share (f:=fun z : Paints n => (order K hn z,upto (n+n)))
      (g:=fun z s e => turnReal s.2 (place (s.1,z,e)))
      (pair (orderCode K hn) (uptoCode _)) _).equal _
    rotate_left 1
    · apply colorTable
      exact (pair (atom .fst).proj₂.proj₂ ((pair (atom .fst).proj₂.proj₁
        (pair (atom .fst).proj₁ (atom .snd))).seq p)).seq (turnCode _)
    · intro z; funext e; exact place_eq K hn z e
  · ring_nf; omega

end WLMI.Far
end

/-! # Highest second component for a given first component -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build WLMI.Flag WLMI.Ordering
variable {K X : Type} [Field K] [DecidableEq K] {n m r a b t h l J : ℕ}

abbrev Catalog (n : ℕ) := Paints n × ListOf n

def test (z : Catalog n) (x : ℝ) (j : Fin (n+n)) := decide (z.1.1 (z.2 j) ≤ x)
def length (z : Catalog n) (x : ℝ) := Bisect.lower (test z x) (levels (n+n))
def fetch (z : Catalog n) (x : ℝ) (a : ℕ) :=
  ((MM.inside (n+n) (a-1)).map fun i =>
    if z.1.1 (z.2 i) = x then z.1.2 (z.2 i) else 0).getD 0
def read (z : Catalog n) (x : ℝ) := fetch z x (length z x)

theorem missing {z : Catalog n} {x : ℝ} (h : ¬∃ i, z.1.1 i = x) :
    read z x = lookup z.1.1 z.1.2 x := by
  push Not at h
  have he : seek z.1.2 (fun i => decide (z.1.1 i = x)) = none := by
    cases hv : seek z.1.2 (fun i => decide (z.1.1 i = x)) with
    | none => rfl
    | some u => exact (h u.2 (of_decide_eq_true (high_mem hv).1)).elim
  unfold read fetch lookup high
  rw [he]
  cases MM.inside (n+n) (length z x-1) <;> simp [h]

variable (K : Type) [Field K] [DecidableEq K] (hn : 0 < n) (z : Paints n)
theorem firstBound (x : ℝ) :
    length (z,order K hn z) x = #(univ.filter fun i => z.1 i ≤ x) := by
  have h : #(univ.filter fun i => z.1 i ≤ x) ≤ n+n :=
    (card_le_univ _).trans_eq (by simp [Color,mul_two])
  apply Bisect.lower_ok h _ (Nat.le_pow_clog (by decide) _)
  intro i; unfold test; rw [decide_eq_true_eq]
  exact pref K hn z (fun i => z.1 i ≤ x) (by unfold precedes; grind) i

theorem read_ok (x : ℝ) :
    read (z,order K hn z) x = lookup z.1 z.2 x := by
  by_cases h : ∃ i, z.1 i = x
  · obtain ⟨j,hj⟩ := h
    let v := order K hn z
    let P := fun i => z.1 i ≤ x
    let c := #(univ.filter P)
    have hm := pref K hn z P (by unfold P precedes; grind)
    have hp : 0 < c := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj.le⟩⟩
    have ht : c ≤ n+n := (card_le_univ _).trans_eq (by simp [Color,mul_two])
    let i : Fin (n+n) := ⟨c-1,by omega⟩
    have hi : z.1 (v i) ≤ x := (hm i).mpr (show c-1 < c by omega)
    have hs (k : Hue n) (hk : z.1 k = x) : z.1 (v i) = x ∧ z.2 k ≤ z.2 (v i) := by
      obtain ⟨u,rfl⟩ := (bij K hn z).surjective k
      have hc : u.val < c := (hm u).mp hk.le
      have hx : u ≤ i := by change u.val ≤ c-1; omega
      rcases mono K hn z hx with hl|⟨he,hv⟩
      · exact ((hk.symm.trans_lt hl).not_ge hi).elim
      · exact ⟨he.symm.trans hk,hv⟩
    have hv := (hs j hj).1
    have hb : read (z,v) x = z.2 (v i) := by
      have hh : MM.inside (n+n) (c-1) = some i := by simp [MM.inside,i,show c-1<n+n by omega]
      unfold read fetch
      rw [show length (z,v) x = c from firstBound K hn z x,hh]
      simp [hv]
    rw [show read (z,order K hn z) x = z.2 (v i) from hb]
    unfold lookup
    refine le_antisymm (high_ge _ (by simpa using hv)) ?_
    obtain ⟨u,hu,he⟩ := high_point (fun i => decide (z.1 i = x)) z.2 (e:=j) (by simp [hj])
    exact he.trans_le (hs u (of_decide_eq_true hu)).2
  · exact missing (z:=(z,order K hn z)) h

end WLMI.Far
end

/-! # Using the sorted price classes during projection and reverse substitution -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build WLMI.Flag WLMI.Ordering
variable {K X : Type} [Field K] [DecidableEq K] {n m r a b t h l J : ℕ}

def readCode : Build K (fun z : Catalog n × ℝ => read z.1 z.2)
    (1000*(levels (n+n)+1)) := by
  have C : Build K (fun z : (Catalog n × ℝ) × Fin (n+n) => test z.1.1 z.1.2 z.2) 100 := by
    apply Build.limit
    · unfold test; chrom
    · norm_num
  apply Build.limit
  · apply Build.share (f:=fun z : Catalog n × ℝ => length z.1 z.2)
      (g:=fun z u => fetch z.1 z.2 u)
    · exact Bisect.code (F:=fun z : Catalog n × ℝ => test z.1 z.2) C _
    · unfold fetch
      apply getD
      · apply mapO
        · exact ((pair (atom .snd) (atom .oneNat)).seq (atom .nsub)).seq (atom (.inside _))
        · chrom
      · exact atom .zero
  · norm_num; ring_nf; omega

def bookCode (hn : 0 < n) : Build K
    (fun z : Paints n × Price m => fun i => lookup z.1.1 z.1.2 (z.2 i))
    (20000*(n+m+1)*(levels (n+n)+1)) := by
  apply Build.limit
  · refine' (Build.share (f:=fun z : Paints n × Price m => order K hn z.1)
      (g:=fun z d i => read (z.1,d) (z.2 i))
      ((atom .fst).seq (orderCode K hn)) _).equal _
    rotate_left 1
    · apply colorTable
      exact (pair (pair (atom .fst).proj₁.proj₁ (atom .fst).proj₂)
        (atColor (atom .fst).proj₁.proj₂ (atom .snd))).seq readCode
    · intro z; funext i; exact read_ok K hn z.1 (z.2 i)
  · ring_nf; omega

def priceFee (n : ℕ) := 100000*(n+1)*(levels (n+n)+1)

def look : Skin.Split.Lookups K n (priceFee n) := by
  intro i j he
  subst n
  by_cases hi : 0 < i
  · apply Build.limit
    · exact (pair (pair (atom .fst).proj₂.proj₁ (atom .fst).proj₂.proj₂.proj₁)
        ((pair (atom .fst).proj₂.proj₁ (atom .snd)).seq stretchCode)).seq (bookCode hi)
    · have h : levels (i+i) ≤ levels (i+j+(i+j)) :=
        Nat.clog_mono_right _ (by omega)
      unfold priceFee
      calc
        _ ≤ 10000*(i+j+1)+20000*(i+(i+j)+1)*(levels (i+j+(i+j))+1) := by gcongr; omega
        _ ≤ _ := by ring_nf; omega
  have hz : i = 0 := by omega
  subst i
  apply Build.limit
  · apply (colorTable (K:=K) (n:=0+j) (f:=fun (_ : Memo 0 × Wt j) _ => (0:ℝ))
      (atom .zero)).equal
    intro z; funext e
    unfold extended lookup high
    have hv (x : ℝ) : seek z.1.2.2.1 (fun i => decide (z.1.2.1 i = x)) = none := by
      cases hs : seek z.1.2.2.1 (fun i => decide (z.1.2.1 i = x)) with
      | none => rfl
      | some u => exact Fin.elim0 u.2.1
    simp [hv]
  · unfold priceFee; ring_nf; omega

def combine (hn : 0 < n) :
    Build K (fun z : Price n × Price n × X × Notes (Fin n) =>
      (z.2.2.1,rewriteNote z.1 z.2.1 z.2.2.2)) (priceFee n) := by
  apply Build.limit
  · exact pair (atom .snd).proj₂.proj₁
      (pair ((pair (atom .fst) (atom .snd).proj₂.proj₂.proj₁).seq (lexCode hn))
        (pair ((pair (atom .snd).proj₁ (atom .snd).proj₂.proj₂.proj₂.proj₁).seq addPaint)
          ((pair (atom .snd).proj₁ (atom .snd).proj₂.proj₂.proj₂.proj₂).seq addPaint)))
  · unfold priceFee; ring_nf; omega

end WLMI.Far
end

/-! # Injectively naming price classes in the sampling field -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Far
open Function Finset Model Model.Build WLMI.Flag WLMI.Ordering
variable {K X : Type} [Field K] [DecidableEq K] {n m r a b t h l J : ℕ}

def step (t : ℕ) := (decide (t%2 = 1),t/2)
def binary (l t : ℕ) : Word l := produce step l t

theorem same {x y : ℕ} (hx : x < 2^l) (hy : y < 2^l) (he : binary l x = binary l y) : x = y := by
  induction l generalizing x y with
  | zero => simp only [pow_zero] at *; omega
  | succ l ih =>
    rw [pow_succ] at hx hy
    have he' : binary l (x/2) = binary l (y/2) := by
      funext i; simpa [binary,produce,step] using congrFun he i.succ
    have hb := ih (by omega) (by omega) he'
    have ha : x%2 = 1 ↔ y%2 = 1 := by
      simpa [binary,produce,step] using congrFun he 0
    omega

def binaryCode (l : ℕ) : Build K (binary l) (100*(l+1)) := by
  apply Build.limit
  · exact emit (g:=fun _ x => step x) _ (atom .copy)
      (pair (nEq ((pair (atom .snd) (natural 2)).seq (atom .nmod)) (atom .oneNat))
        ((pair (atom .snd) (natural 2)).seq (atom .ndiv)))
  · ring_nf; omega

def distinguish (s : Alphabet K l) (p : Price n) (e : Hue n) :=
  letter s (binary l #(univ.filter fun i => p i ≤ p e))

theorem separates {s : Alphabet K l} (hs : Distinct s) (hh : n+n < 2^l) (p : Price n)
    (i j : Hue n) : distinguish s p i = distinguish s p j ↔ p i = p j := by
  refine ⟨?_,by intro h; simp [distinguish,h]⟩
  intro h
  have bound (x : Hue n) : #(univ.filter fun i => p i ≤ p x) < 2^l :=
    lt_of_le_of_lt ((card_le_univ _).trans_eq (by simp [Color,mul_two])) hh
  have lt (i j : Hue n) (he : p i < p j) :
      #(univ.filter fun k => p k ≤ p i) < #(univ.filter fun k => p k ≤ p j) :=
    card_lt_card ⟨fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans he.le⟩,
      fun g => he.not_ge ((mem_filter.mp (g (mem_filter.mpr ⟨mem_univ j,le_rfl⟩))).2)⟩
  have he := same (bound i) (bound j) (hs h)
  exact le_antisymm (le_of_not_gt (fun hx => (lt j i hx).ne he.symm))
    (le_of_not_gt (fun hx => (lt i j hx).ne he))

def nameCode (hn : 0 < n) : Build K
    (fun z : Alphabet K l × Price n => distinguish z.1 z.2)
    (40000*(n+1)*(levels (n+n)+l+1)) := by
  let p : Build K (fun z : Catalog n × ℝ => length z.1 z.2) (7+(levels (n+n)+1)*200) := by
    refine Bisect.code (a:=100) (F:=fun z : Catalog n × ℝ => test z.1 z.2) ?_ _
    apply Build.limit
    · unfold test; chrom
    · norm_num
  apply Build.limit
  · refine' (Build.share (f:=fun z : Alphabet K l × Price n =>
        ((z.2,z.2),order K hn (z.2,z.2)))
      (g:=fun z c i => letter z.1 (binary l (length c (z.2 i))))
      (pair (pair (atom .snd) (atom .snd)) ((pair (atom .snd) (atom .snd)).seq
        (orderCode K hn))) _).equal _
    rotate_left 1
    · apply colorTable
      let u := atom (.fst (X:=(Alphabet K l × Price n) × Catalog n) (Y:=Hue n)) (K:=K)
      exact (pair u.proj₁.proj₁ (((pair u.proj₂ (atColor u.proj₁.proj₂ (atom .snd))).seq p).seq
        (binaryCode l))).seq letterCode
    · intro z; funext i; rw [firstBound]; rfl
  · ring_nf; omega

end WLMI.Far
end
