import NR53.SlotBlockIndex
import NR53.TournamentPaid

/-! Place a list at increasing dyadic addresses. Points separated by enough ordinals cannot lie in the same smaller block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c d e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}

def place (h i n j : ℕ) := base h i + j*2^h/n
def slots (h i n : ℕ) := (range n).image (place h i n)

theorem place_in (h i : ℕ) (l : j < n) : idx (place h i n j) h = i := by
  have t : 0 < n := by omega
  rw [idx_iff,place]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left
    ((Nat.div_lt_iff_lt_mul t).mpr (by rw [Nat.mul_comm (2^h)];gcongr)) _⟩

theorem place_gap (t : 0 < n) (l : j ≤ k) (d : r ≤ h)
    (e : n ≤ (k-j)*2^(h-r)) (i : ℕ) :
    place h i n j + 2^r ≤ place h i n k := by
  have y := Nat.mul_le_mul_right (2^r) e
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel d] at y
  rw [place,place,add_assoc]
  apply Nat.add_le_add_left
  rw [Nat.le_div_iff_mul_le t,add_mul,Nat.mul_comm (2^r)]
  refine (Nat.add_le_add (Nat.div_mul_le_self _ _) y).trans_eq ?_
  rw [← add_mul,Nat.add_sub_of_le l]

theorem place_strict (t : 0 < n) (u : n ≤ 2^h) (i : ℕ) : StrictMono (place h i n) := by
  intro j k l
  have e := place_gap (r:=0) t l.le (Nat.zero_le h) (u.trans
    (Nat.le_mul_of_pos_left (2^h) (Nat.sub_pos_of_lt l))) i
  simpa using e

theorem slots_card (h i : ℕ) (e : n ≤ 2^h) : #(slots h i n) = n := by
  by_cases l : n = 0
  · simp [slots,l]
  rw [slots,card_image_of_injective _ (place_strict (by omega) e i).injective,card_range]

theorem slots_idx (l : a ∈ slots h i n) : idx a h = i := by
  obtain ⟨j,b,rfl⟩ := mem_image.mp l
  exact place_in h i (mem_range.mp b)

/-! Geometric capacities for a sparse ordered file. Twice the logarithmic height suffices for all allocated handles. -/
def limit : ℕ → ℕ
  | 0 => 1
  | h+1 => (3*limit h+1)/2

theorem limit_pos (h : ℕ) : 0 < limit h := by
  induction h with
  | zero => decide
  | succ h ih => rw [limit];omega

theorem limit_step (h : ℕ) :
    limit h ≤ limit (h+1) ∧ limit (h+1) ≤ 2*limit h := by
  rw [limit];omega

theorem limit_le (h : ℕ) : limit h ≤ 2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [pow_succ']
    exact (limit_step h).2.trans (Nat.mul_le_mul_left _ ih)

theorem limit_two (h : ℕ) : 2^h ≤ limit (2*h) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [pow_succ',Nat.mul_succ,limit,limit]
    omega

theorem limit_grow (h k : ℕ) : limit (h+k) ≤ 2^k*limit h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc,pow_succ',mul_assoc]
    exact (limit_step _).2.trans (Nat.mul_le_mul_left _ ih)

/-! A single insertion rewrites one dyadic region, leaving every coordinate outside that region intact. -/
def strip (S : Finset ℕ) (a h : ℕ) := block S h (idx a h)
def renewed (S : Finset ℕ) (a h : ℕ) := slots h (idx a h) (#(strip S a h)+1)
def refile (S : Finset ℕ) (a h : ℕ) := S \ strip S a h ∪ renewed S a h

theorem kept_iff : b ∈ S \ strip S a h ↔ b ∈ S ∧ idx b h ≠ idx a h := by
  simp only [strip,mem_sdiff,mem_block]
  tauto

theorem restored_idx (m : b ∈ renewed S a h) : idx b h = idx a h := slots_idx m

theorem separate (S : Finset ℕ) (a h : ℕ) :
    Disjoint (S \ strip S a h) (renewed S a h) :=
  disjoint_left.mpr fun _ x y => (kept_iff.mp x).2 (restored_idx y)

theorem renewed_card (e : #(strip S a h) < limit h) :
    #(renewed S a h) = #(strip S a h)+1 :=
  slots_card _ _ (e.trans_le (limit_le h))

theorem refile_card (e : #(strip S a h) < limit h) :
    #(refile S a h) = #S+1 := by
  rw [refile,card_union_of_disjoint (separate ..),renewed_card e,← add_assoc,
    card_sdiff_add_card_eq_card (show strip S a h ⊆ S from block_sub ..)]

theorem block_replaced (q : r ≤ h) (e : idx a r = i) :
    block (refile S a h) r i = block (renewed S a h) r i := by
  subst i
  ext b
  simp only [mem_block,refile,mem_union,kept_iff]
  exact ⟨fun l => ⟨l.1.resolve_left (fun u => u.2 (parent_idx q l.2)),l.2⟩,
    fun l => ⟨.inr l.1,l.2⟩⟩

theorem block_below (S : Finset ℕ) (a i : ℕ) (q : r ≤ h) :
    block (refile S a h) r i = block S r i ∨
    block (refile S a h) r i = block (renewed S a h) r i := by
  by_cases d : idx i (h-r) = idx a h
  · right
    ext b
    by_cases e : idx b r = i
    · have t : idx b h = idx a h := by
        rw [← Nat.add_sub_of_le q,idx_add,e,Nat.add_sub_of_le q];exact d
      simp only [mem_block,refile,mem_union,kept_iff,e,t];tauto
    simp [e]
  left
  ext b
  by_cases e : idx b r = i
  · have t : idx b h ≠ idx a h := by
      rw [← Nat.add_sub_of_le q,idx_add,e,Nat.add_sub_of_le q];exact d
    have u : b ∉ renewed S a h := fun s => t (restored_idx s)
    simp only [mem_block,refile,mem_union,kept_iff,e,u];tauto
  simp [e]

/-! Exact change of the counts used above the rebalanced subtree. -/
theorem block_over (S : Finset ℕ) (a : ℕ) (l : h ≤ r) :
    strip (refile S a h) a r = strip S a r \ strip S a h ∪ renewed S a h := by
  ext b
  simp only [strip,mem_block,refile,mem_sdiff,mem_union]
  have u : b ∈ renewed S a h → idx b r = idx a r := fun q => parent_idx l (restored_idx q)
  tauto

theorem block_away (S : Finset ℕ) (l : h ≤ r) (e : j ≠ idx a r) :
    block (refile S a h) r j = block S r j := by
  ext b
  by_cases t : idx b r = j
  · have u : idx b h ≠ idx a h := fun m => e (t.symm.trans (parent_idx l m))
    have w : b ∉ renewed S a h := fun m => u (restored_idx m)
    simp only [mem_block,refile,mem_union,kept_iff,t,w];tauto
  simp [t]

theorem strip_card (l : h ≤ r) (e : #(strip S a h) < limit h) :
    #(strip (refile S a h) a r) = #(strip S a r)+1 := by
  have s : strip S a h ⊆ strip S a r := block_along l a
  have d : Disjoint (strip S a r \ strip S a h) (renewed S a h) :=
    (separate S a h).mono_left (sdiff_subset_sdiff (block_sub ..) (Subset.refl _))
  rw [block_over S a l,card_union_of_disjoint d,renewed_card e,← add_assoc,
    card_sdiff_add_card_eq_card s]

theorem refile_bounded (u : ∀ b ∈ S, b < 2^H) (l : h ≤ H) (e : a < 2^H) :
    ∀ b ∈ refile S a h, b < 2^H := by
  intro b z
  rcases mem_union.mp z with t|t
  · exact u _ (mem_sdiff.mp t).1
  have v := (parent_idx l (restored_idx t)).trans (above_root e le_rfl)
  simpa [base] using (idx_iff.mp v).2

/-! An even redistribution leaves enough space in every proper descendant block to restart its credit at zero. -/
def excess (h c : ℕ) := 4*c - (3*limit h+5)

theorem excess_mono (h : ℕ) (l : a ≤ b) : excess h a ≤ excess h b :=
  Nat.sub_le_sub_right (Nat.mul_le_mul_left _ l) _

theorem excess_inc (h c : ℕ) : excess h (c+1) ≤ excess h c + 4 := by
  unfold excess
  omega

theorem excess_full (h : ℕ) : limit (h+1) ≤ 2*excess h (limit h) + 10 := by
  have l := (limit_step h).2
  unfold excess
  omega

theorem spread_limit (z : h < k) (w : (n-1)*2^(k-h) < limit k) :
    n ≤ limit h ∧ excess h n = 0 := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show h+1 ≤ k from z)
  rw [e,show h+1+d-h=d+1 by omega,pow_succ,← mul_assoc] at w
  have y := w.trans_le (limit_grow (h+1) d)
  rw [Nat.mul_right_comm,Nat.mul_comm _ (2^d)] at y
  have t := Nat.lt_of_mul_lt_mul_left y
  unfold excess
  rw [limit] at t
  omega

/-! Every descendant of the rebuilt block satisfies both the capacity and the amortized reserve condition. -/
theorem slots_density (d : r < h) (l : n ≤ limit h) :
    #(block (slots h i n) r j) ≤ limit r ∧ excess r #(block (slots h i n) r j) = 0 := by
  by_cases t : n = 0
  · simp [slots,t,block,excess]
  have p : 0 < n := Nat.pos_of_ne_zero t
  let A := (range n).filter fun k => idx (place h i n k) r = j
  have sub : block (slots h i n) r j ⊆ A.image (place h i n) := by
    intro x b
    obtain ⟨g,e⟩ := mem_block.mp b
    obtain ⟨k,z,rfl⟩ := mem_image.mp g
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨z,e⟩,rfl⟩
  have q := (card_le_card sub).trans card_image_le
  apply spread_limit d
  by_cases f : A.Nonempty
  · let u := A.min' f
    let v := A.max' f
    have y : A ⊆ Icc u v := fun a b => mem_Icc.mpr ⟨A.min'_le a b,A.le_max' a b⟩
    have w : u ≤ v := A.min'_le v (A.max'_mem f)
    have c := q.trans (card_le_card y)
    rw [Nat.card_Icc] at c
    have b := (idx_iff.mp (mem_filter.mp (A.min'_mem f)).2).1
    have a := (idx_iff.mp (mem_filter.mp (A.max'_mem f)).2).2
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (show
      #(block (slots h i n) r j)-1 ≤ v-u by omega)) (lt_of_lt_of_le ?_ l)
    by_contra! m
    have e := place_gap p w d.le m i
    exact (not_lt_of_ge ((Nat.add_le_add_right b _).trans e)) a
  rw [not_nonempty_iff_eq_empty.mp f,card_empty] at q
  rw [Nat.eq_zero_of_le_zero q]
  simpa using limit_pos h

/-! The unique suitable rewrite height sits one level above the highest saturated block on the insertion path. -/
structure Fit (H : ℕ) (S : Finset ℕ) : Prop where
  width : ∀ a ∈ S, a < 2^H
  cap : ∀ r ≤ H, ∀ j, #(block S r j) ≤ limit r

structure Choice (S : Finset ℕ) (a H h : ℕ) : Prop where
  bound : h ≤ H
  free : ∀ r, h ≤ r → r ≤ H → #(strip S a r) < limit r
  prior : h = 0 ∨ ∃ j, h = j+1 ∧ limit j ≤ #(strip S a j)

theorem Choice.enough (l : Choice S a H h) : #(strip S a h) < limit h :=
  l.free h le_rfl l.bound

theorem Fit.empty (H : ℕ) : Fit H ∅ := by
  constructor <;> simp [block]

theorem Choice.below (l : Choice S a H h) (r' : r < h) (j : ℕ) :
    (block (refile S a h) r j = block S r j) ∨
    (#(block (refile S a h) r j) ≤ limit r ∧
      excess r #(block (refile S a h) r j) = 0) := by
  rcases block_below S a j r'.le with e|e
  · exact .inl e
  right
  rw [e]
  exact slots_density r' l.enough

theorem Choice.reset (l : Choice S a H h) (r' : r < h) :
    excess r #(strip (refile S a h) a r) = 0 := by
  unfold strip
  rw [block_replaced r'.le rfl]
  exact (slots_density r' l.enough).2

/-! One layout replacement preserves capacities. The sum of prepaid excess occupancies increases at only one block per level. -/
theorem Fit.preserved (f : Fit H S) (e : a < 2^H) (l : Choice S a H h) :
    Fit H (refile S a h) := by
  refine ⟨refile_bounded f.width l.bound e,?_⟩
  intro r b j
  rcases lt_or_ge r h with d|d
  · rcases l.below d j with t|t
    · rw [t];exact f.cap r b j
    exact t.1
  by_cases y : j = idx a r
  · subst j
    change #(strip (refile S a h) a r) ≤ _
    rw [strip_card d l.enough]
    exact l.free _ d b
  rw [block_away _ d y]
  exact f.cap r b j

def credit (S : Finset ℕ) (r j : ℕ) := excess r #(block S r j)
def layer (H : ℕ) (S : Finset ℕ) (r : ℕ) := ∑ j ∈ range (2^H), credit S r j
def reserve (H : ℕ) (S : Finset ℕ) := ∑ r ∈ range H, layer H S r

@[simp] theorem reserve_empty (H : ℕ) : reserve H ∅ = 0 := by
  simp [reserve,layer,credit,block,excess]

theorem Choice.lower (l : Choice S a H h) (e : r < h) (j : ℕ) :
    credit (refile S a h) r j ≤ credit S r j := by
  unfold credit
  rcases l.below e j with t|t
  · rw [t]
  rw [t.2]
  exact Nat.zero_le _

theorem Choice.layer_inc (l : Choice S a H h) (w : a < 2^H) (r : ℕ) :
    layer H (refile S a h) r ≤ layer H S r + 4 := by
  rcases lt_or_ge r h with z|z
  · exact (sum_le_sum fun i _ => l.lower z i).trans (Nat.le_add_right ..)
  have u := mem_range.mpr ((idx_small r).trans_lt w)
  have y : credit (refile S a h) r (idx a r) ≤ credit S r (idx a r)+4 := by
    change excess r #(strip _ a r) ≤ excess r #(strip _ a r)+4
    rw [strip_card z l.enough]
    exact excess_inc ..
  have d : ∑ j ∈ (range (2^H)).erase (idx a r), credit (refile S a h) r j =
      ∑ j ∈ (range (2^H)).erase (idx a r), credit S r j :=
    sum_congr rfl fun j e => by rw [credit,block_away _ z (mem_erase.mp e).1,credit]
  unfold layer
  rw [← sum_erase_add _ _ u,← sum_erase_add _ (credit S r) u,d,add_assoc]
  exact Nat.add_le_add_left y _

/-! A saturated child releases enough credit for the entire redistribution. The potential concerns only the proof and is not computed by the program. -/
theorem Choice.layer_drop (l : Choice S a H h) (w : a < 2^H) (e : r < h)
    (f : limit r ≤ #(strip S a r)) :
    layer H (refile S a h) r + excess r (limit r) ≤ layer H S r := by
  have u := mem_range.mpr ((idx_small r).trans_lt w)
  have y : credit (refile S a h) r (idx a r) = 0 := l.reset e
  unfold layer
  rw [← sum_erase_add _ _ u,← sum_erase_add _ (credit S r) u,y,add_zero]
  exact Nat.add_le_add (sum_le_sum fun i _ => l.lower e i) (excess_mono r f)

theorem Choice.debit (l : Choice S a H h) (w : a < 2^H) :
    (#(strip S a h)+1) + 2*reserve H (refile S a h) ≤ 8*H+10+2*reserve H S := by
  have y (G : Finset ℕ) :
      ∑ r ∈ G, layer H (refile S a h) r ≤ (∑ r ∈ G, layer H S r) + #G*4 := by
    simpa [sum_add_distrib] using (sum_le_sum (s:=G) fun i _ => l.layer_inc w i)
  have a₀ := l.enough
  unfold reserve
  rcases l.prior with z|⟨j,z,f⟩
  · subst h
    rw [limit] at a₀
    have t := y (range H)
    rw [card_range] at t
    omega
  have b := l.bound
  have f₀ := l.layer_drop w (show j < h by omega) f
  have k := excess_full j
  rw [← z] at k
  have u := mem_range.mpr (show j < H by omega)
  have t := y ((range H).erase j)
  rw [card_erase_of_mem u,card_range] at t
  rw [← sum_erase_add _ _ u,← sum_erase_add _ (layer H S) u]
  omega

end NR53.OrderTree
