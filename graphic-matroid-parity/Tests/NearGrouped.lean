import Tests.NearPath
import GMP.Screen.Exact
import GMP.Preprocess
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Certificates for the two actual greedy scans

For an independence system a feasible set is the output of a greedy pass
if every excluded label has an earlier accepted label blocking it. We
use this sufficient condition only for the grouped star.
-/

namespace GMP.NearCapacity

open Finset
variable {n m : ℕ}

def priority (rev : Bool) (p : Fin m) := if rev then m-1-p.val else p.val

structure Certificate (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m))
    (rev : Bool) : Prop where
  good : G.Feasible J
  blocks : ∀ p ∉ J, ∃ q ∈ J, priority rev q < priority rev p ∧ ¬ G.Feasible {p,q}

def seen (J : Finset (Fin m)) (rev : Bool) (i : ℕ) := J.filter (fun p => priority rev p < i)

variable {G : Instance (Fin n) (Fin m)} {J : Finset (Fin m)} {rev : Bool}

theorem final_seen : seen J rev m = J := by
  apply filter_true_of_mem
  intro p _
  unfold priority
  split <;> omega

theorem Certificate.next (c : Certificate G J rev) (p : Fin m) (i : ℕ)
    (key : priority rev p = i) :
    Greedy.next G (seen J rev i) p = seen J rev (i+1) := by
  have same (q : Fin m) : priority rev q = i ↔ q = p := by
    rw [← key]
    cases rev <;> simp [priority] <;> omega
  have test := (Driver.Serial.test_iff G.matrix (insert p (seen J rev i))).trans
    (G.feasible_iff_independent _).symm
  rw [Greedy.next]
  by_cases wanted : p ∈ J
  · rw [ite_eq_left (test.mpr (G.feasible_subset c.good
      (insert_subset wanted (filter_subset _ _))))]
    ext q
    rw [mem_insert,← same, seen, seen, mem_filter, mem_filter]
    by_cases eq : q = p
    · subst q
      simp [wanted,key]
    have no := (same q).not.mpr eq
    simp only [no,false_or]
    rw [show priority rev q < i+1 ↔ priority rev q < i by omega]
  obtain ⟨q,hq,earlier,no⟩ := c.blocks p wanted
  rw [ite_eq_right (fun yes => no (G.feasible_subset (test.mp yes)
    (insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr
      (mem_insert_of_mem (mem_filter.mpr ⟨hq,earlier.trans_eq key⟩))))))]
  ext z
  rw [seen, seen, mem_filter, mem_filter]
  by_cases hz : z ∈ J
  · have : priority rev z ≠ i := (same z).not.mpr (fun e => wanted (e ▸ hz))
    simp only [hz,true_and]
    omega
  simp [hz]

theorem Certificate.increasing (c : Certificate G J false) :
    (Greedy.run (GMP.encode G)).1 = GMP.mask J := by
  have eq (i : ℕ) (hi : i ≤ m) : Greedy.through G i = seen J false i := by
    induction i with
    | zero => simp [seen,Greedy.through,Driver.greedy]
    | succ i ih =>
      rw [Greedy.through_step G hi,ih (by omega)]
      exact c.next _ _ rfl
  exact (Greedy.run_spec G).1.trans (congrArg GMP.mask
    ((Greedy.through_end G).symm.trans ((eq m le_rfl).trans final_seen)))

open Screen Reduction.ArrayCode Execution

private theorem prefix_step (x : GMP.Input) (m i : ℕ) :
    prefixRun x m (i+1) =
      let w := prefixRun x m i
      let z := Greedy.offer w.1.1.1.2 (w.1.1.2-(i+1)) w.1.2
      ((w.1.1,z.1),w.2+(z.2+4)+2) := by
  simp only [prefixRun,Cost.loop_succ,step_run]

private theorem prefix_ok (c : Certificate G J true) (i : ℕ) (hi : i ≤ m) :
    let w := prefixRun (GMP.encode G) m i
    w.1.1 = (GMP.encode G,m) ∧ Greedy.Snapshot G (seen J true i) w.1.2 := by
  induction i with
  | zero =>
    have emp : seen J true 0 = ∅ := by simp [seen]
    rw [emp]
    exact ⟨rfl,Greedy.initial G⟩
  | succ i ih =>
    obtain ⟨env,prior⟩ := ih (by omega)
    let p : Fin m := ⟨m-(i+1),by omega⟩
    have key : priority true p = i := by simp [p,priority]; omega
    have fresh : p ∉ seen J true i := by simp [seen,key]
    have st := (prior.offer fresh).1
    rw [c.next p i key] at st
    simp only [prefix_step,env]
    exact ⟨trivial,st⟩

private theorem reverse_mask (c : Certificate G J true) :
    (run scan (GMP.encode G)).1 = (GMP.encode G,GMP.mask J) := by
  obtain ⟨same,bits,_⟩ := prefix_ok c m le_rfl
  rw [final_seen] at bits
  have hn : (GMP.encode G).1 = n := rfl
  have sz : numPairs (GMP.encode G).2 = (m,3) := numPairs_encode G
  simp only [scan,run_bind,pairs_run,sz,run_output,Transfer.run,sweep,run_pipe,
    start_run,Cost.bind,keep,ReadView.run,Cost.alloc,hn,run_loop]
  simp only [prefixRun,hn] at same bits
  rw [same,bits]

private theorem emitted {X Y Z : Type} (u : P X Y) (v : P Y Z) (x : X) :
    ((Code.pipe u v).eval x).1 = (run v (run u x).1).1 := by
  have eq := congrArg Prod.fst (run_pipe u v x)
  exact eq

theorem Certificate.decreasing (c : Certificate G J true) :
    (front.eval (GMP.encode G)).1 = ((GMP.encode G,GMP.mask J),full n m J.card) := by
  rw [front,emitted,reverse_mask c]
  exact (check_run (GMP.encode G) J).1

end GMP.NearCapacity

/-!
# A grouped star on consecutive vertex and pair indices

A group has 2k+2 leaves. In its input block, the k path labels with odd
zero-based positions precede the k+1 with even positions. The last p pairs
share a separate spoke. Every occurrence denotes a separate edge.
-/

namespace GMP.NearCapacity.Star

open Finset
open scoped symmDiff

abbrev N (k t p : ℕ) := t*(2*k+2)+(p+1)+1
abbrev M (k t p : ℕ) := t*(k+(k+1))+p
abbrev Id (k t p : ℕ) := (Fin t × (Fin k ⊕ Fin (k+1))) ⊕ Fin p
abbrev Leaf (k t p : ℕ) := (Fin t × Fin (2*k+2)) ⊕ Fin (p+1)

variable {k t p : ℕ}

def label : Id k t p ≃ Fin (M k t p) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl (Fin t)) finSumFinEquiv).trans
    finProdFinEquiv) (Equiv.refl (Fin p))).trans finSumFinEquiv

def vertex : Leaf k t p ≃ Fin (t*(2*k+2)+(p+1)) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin (p+1)))).trans finSumFinEquiv

def place : Fin k ⊕ Fin (k+1) → ℕ
  | .inl i => 2*i.val+1
  | .inr i => 2*i.val

theorem place_le (i : Fin k ⊕ Fin (k+1)) : place i ≤ 2*k := by
  cases i <;> simp only [place] <;> omega

def code : Id k t p → ℕ × ℕ
  | .inl (g,i) => (g.val,place i)
  | .inr j => (t,j.val)

theorem code_inj : Function.Injective (code (k:=k) (t:=t) (p:=p)) := by
  rintro (⟨g,a|a⟩|a) (⟨h,b|b⟩|b) <;> simp [code,place,Fin.ext_iff] <;> omega

theorem group_le (x : Id k t p) : (code x).1 ≤ t := by
  rcases x with ⟨g,i⟩ | j <;> simp [code]

def tip : Id k t p → Bool → Leaf k t p
  | .inl (g,i), b => .inl (g,⟨place i + b.toNat, by
      have := place_le i
      cases b <;> simp <;> omega⟩)
  | .inr j, b => .inr (if b then j.succ else 0)

def addr : Leaf k t p → ℕ × ℕ
  | .inl (g,i) => (g.val,i.val)
  | .inr j => (t,j.val)

theorem addr_inj : Function.Injective (addr (k:=k) (t:=t) (p:=p)) := by
  rintro (⟨g,a⟩|a) (⟨h,b⟩|b) <;> simp [addr,Fin.ext_iff] <;> omega

theorem tip_addr (x : Id k t p) (b : Bool) :
    addr (tip x b) = ((code x).1, if (code x).1 = t ∧ b = false then 0
      else (code x).2 + b.toNat) := by
  rcases x with ⟨g,i⟩ | j
  · simp [addr,tip,code,g.isLt.ne]
  cases b <;> simp [addr,tip,code]

def graph (k t p : ℕ) : Instance (Fin (N k t p)) (Fin (M k t p)) :=
  ⟨fun e => (0,(vertex (tip (label.symm e.1) e.2)).succ)⟩

abbrev Pick (k t p : ℕ) := Finset (Fin (M k t p))

theorem valid (J : Pick k t p) :
    (graph k t p).Feasible J ↔
      ∀ x y : Id k t p, label x ∈ J → label y ∈ J →
      ∀ a b, tip x a = tip y b → x = y := by
  constructor
  · intro h x y hx hy a b eq
    have same : (graph k t p).edge (label x,a) = (graph k t p).edge (label y,b) := by
      simp [graph,eq]
    have incidence : (graph k t p).incidence (label x,a) =
        (graph k t p).incidence (label y,b) := by
      funext v
      simp only [Instance.incidence,Instance.endsAt,same]
    have inj := (graph k t p).independent_of_forest h
    exact label.injective (congrArg Prod.fst (inj.injOn (Instance.mem_positions.mpr hx)
      (Instance.mem_positions.mpr hy) incidence))
  intro h T sub ne
  obtain ⟨⟨q,b⟩,inside⟩ := ne
  let v := (vertex (tip (label.symm q) b)).succ
  have nz : (0 : Fin (N k t p)) ≠ v := (Fin.succ_ne_zero _).symm
  refine ⟨v,?_⟩
  rw [Instance.degree,sum_eq_single_of_mem (q,b) inside]
  · change (if (0 : Fin (N k t p)) = v then 1 else 0) + (if v = v then 1 else 0) = 1
    simp [nz]
  rintro ⟨r,a⟩ hr diff
  have other : (vertex (tip (label.symm r) a)).succ ≠ v := by
    intro eq
    have same := vertex.injective (Fin.succ_injective _ eq)
    have hx := Instance.mem_positions.mp (sub hr)
    have hy := Instance.mem_positions.mp (sub inside)
    have e := h (label.symm r) (label.symm q) (by simpa using hx) (by simpa using hy) a b same
    have ab : a = b := by
      rw [e] at same
      have z := congrArg addr same
      rw [tip_addr,tip_addr] at z
      cases a <;> cases b <;> simp at z ⊢ <;> split at z <;> omega
    exact diff (Prod.ext (label.symm.injective e) ab)
  exact show (graph k t p).endsAt (r,a) v = 0 from by
    change (if (0 : Fin (N k t p)) = v then 1 else 0) +
      (if (vertex (tip (label.symm r) a)).succ = v then 1 else 0) = 0
    simp [nz,other]

/-- Group t is the padding group. A group contains path positions
in zero-based order, independently of their input order. -/
def row (J : Pick k t p) (g : ℕ) : Finset ℕ :=
  (J.filter (fun q => (code (label.symm q)).1 = g)).image
    (fun q => (code (label.symm q)).2)

theorem mem_row {J : Pick k t p} {g i : ℕ} :
    i ∈ row J g ↔ ∃ x : Id k t p, label x ∈ J ∧ code x = (g,i) := by
  rw [row,mem_image]
  constructor
  · rintro ⟨q,hq,eq⟩
    obtain ⟨mem,hit⟩ := mem_filter.mp hq
    exact ⟨label.symm q,by simpa,Prod.ext hit eq⟩
  rintro ⟨x,hx,eq⟩
  exact ⟨label x,by simp [hx,eq]⟩

theorem at_code (J : Pick k t p) (x : Id k t p) :
    (code x).2 ∈ row J (code x).1 ↔ label x ∈ J := by
  rw [mem_row]
  constructor
  · rintro ⟨y,hy,eq⟩
    rwa [← show y = x from code_inj eq]
  intro h
  exact ⟨x,h,rfl⟩

theorem sum_rows (J : Pick k t p) :
    J.card = (row J t).card + ∑ g ∈ range t, (row J g).card := by
  let group (q : Fin (M k t p)) := (code (label.symm q)).1
  have maps : (J : Set _).MapsTo group (range (t+1)) := by
    intro q _
    exact mem_range.mpr (Nat.lt_succ_of_le (group_le (label.symm q)))
  rw [card_eq_sum_card_fiberwise maps,add_comm (row J t).card,← sum_range_succ (fun g => (row J g).card)]
  refine sum_congr rfl fun g _ => (card_image_iff.mpr ?_).symm
  intro i hi j hj eq
  apply label.symm.injective
  exact code_inj (Prod.ext (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm) eq)

theorem diff_rows (J I : Pick k t p) (g : ℕ) :
    row (J ∆ I) g = row J g ∆ row I g := by
  ext i
  by_cases h : ∃ x : Id k t p, code x = (g,i)
  · obtain ⟨x,eq⟩ := h
    rw [← show (code x).1 = g by rw [eq],← show (code x).2 = i by rw [eq],
      at_code,mem_symmDiff,mem_symmDiff,at_code,at_code]
  have no (S : Pick k t p) : i ∉ row S g := by
    intro hit
    obtain ⟨x,_,e⟩ := mem_row.mp hit
    exact h ⟨x,e⟩
  simp [mem_symmDiff,no]

theorem last (J : Pick k t p) {g : ℕ} (hg : g < t) {i : ℕ}
    (hi : i ∈ row J g) : i ≤ 2*k := by
  obtain ⟨x,_,e⟩ := mem_row.mp hi
  rcases x with ⟨z,a⟩ | j
  · have : place a = i := congrArg Prod.snd e
    exact this ▸ place_le a
  have : t = g := congrArg Prod.fst e
  omega

theorem pad {J : Pick k t p} (h : (graph k t p).Feasible J) :
    (row J t).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨x,hx,ex⟩ := mem_row.mp hi
  obtain ⟨y,hy,ey⟩ := mem_row.mp hj
  have eq := (valid J).mp h x y hx hy false false
    (addr_inj (by simp [tip_addr,ex,ey]))
  rw [eq,ey] at ex
  exact (Prod.mk.inj ex).2.symm

theorem apart {J : Pick k t p} (h : (graph k t p).Feasible J)
    {g : ℕ} (hg : g < t) {i : ℕ} (hi : i ∈ row J g) : i+1 ∉ row J g := by
  intro hj
  obtain ⟨x,hx,ex⟩ := mem_row.mp hi
  obtain ⟨y,hy,ey⟩ := mem_row.mp hj
  have eq := (valid J).mp h x y hx hy true false
    (addr_inj (by simp [tip_addr,ex,ey,hg.ne]))
  rw [eq,ey] at ex
  simp at ex

end GMP.NearCapacity.Star

/-!
# Legal selections and shortest gains on the grouped star

The Boolean function D marks the groups that have been completed.
The last group has one chosen padding pair z.
-/

namespace GMP.NearCapacity.Star

open Finset
open scoped symmDiff
variable {k t p : ℕ}

def choose (k t : ℕ) (D : ℕ → Bool) (z : Fin p) : Pick k t p :=
  univ.filter fun q =>
    let x := code (label.symm q)
    if x.1 = t then x.2 = z.val else x.2 % 2 = (if D x.1 then 0 else 1)

variable (D : ℕ → Bool) (z : Fin p)

theorem chosen (x : Id k t p) :
    label x ∈ choose k t D z ↔
      (if (code x).1 = t then (code x).2 = z.val
       else (code x).2 % 2 = (if D (code x).1 then 0 else 1)) := by
  simp [choose]

theorem legal : (graph k t p).Feasible (choose k t D z) := by
  apply (valid _).mpr
  intro x y hx hy a b eq
  rw [chosen] at hx hy
  have c := congrArg addr eq
  rw [tip_addr,tip_addr,Prod.mk.injEq] at c
  obtain ⟨g,e⟩ := c
  rw [g] at hx e
  apply code_inj
  apply Prod.ext g
  by_cases isPad : (code y).1 = t
  · rw [ite_eq_left isPad] at hx hy
    exact hx.trans hy.symm
  rw [ite_eq_right isPad] at hx hy
  cases a <;> cases b <;> simp [isPad] at e <;> omega

theorem pad_row : row (choose k t D z) t = {z.val} := by
  have hit := (at_code (choose k t D z) (.inr z)).mpr ((chosen _ _ _).mpr (by simp [code]))
  change z.val ∈ row (choose k t D z) t at hit
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hit)
    ((pad (legal D z)).trans_eq (card_singleton _).symm)).symm

theorem path_row {g : ℕ} (hg : g < t) (i : ℕ) :
    i ∈ row (choose k t D z) g ↔
      i ≤ 2*k ∧ i % 2 = (if D g then 0 else 1) := by
  constructor
  · intro hi
    refine ⟨last _ hg hi,?_⟩
    obtain ⟨x,hx,e⟩ := mem_row.mp hi
    rw [chosen,e] at hx
    simpa [hg.ne] using hx
  rintro ⟨le,parity⟩
  obtain ⟨x,e⟩ : ∃ x : Id k t p, code x = (g,i) := by
    by_cases even : i % 2 = 0
    · exact ⟨.inl (⟨g,hg⟩,.inr ⟨i/2,by omega⟩),Prod.ext rfl
        (show 2*(i/2) = i by omega)⟩
    exact ⟨.inl (⟨g,hg⟩,.inl ⟨i/2,by omega⟩),Prod.ext rfl
      (show 2*(i/2)+1 = i by omega)⟩
  exact mem_row.mpr ⟨x,(chosen _ _ _).mpr (by simp [e,hg.ne,parity]),e⟩

theorem path_size {g : ℕ} (hg : g < t) :
    (row (choose k t D z) g).card = if D g then k+1 else k := by
  cases h : D g
  · have eq : row (choose k t D z) g = (range k).image (fun i => 2*i+1) := by
      ext i
      simp only [path_row D z hg,h,mem_image,mem_range]
      constructor
      · rintro ⟨b,e⟩
        change i % 2 = 1 at e
        exact ⟨i/2,by omega,by omega⟩
      rintro ⟨j,hj,rfl⟩
      simp
      omega
    rw [eq,card_image_of_injective _ (by intro i j e; dsimp at e; omega),card_range]
    rfl
  have eq : row (choose k t D z) g = (range (k+1)).image (fun i => 2*i) := by
    ext i
    simp only [path_row D z hg,h,mem_image,mem_range]
    constructor
    · rintro ⟨b,e⟩
      change i % 2 = 0 at e
      exact ⟨i/2,by omega,by omega⟩
    rintro ⟨j,hj,rfl⟩
    simp
    omega
  rw [eq,card_image_of_injective _ (by intro i j e; dsimp at e; omega),card_range]
  rfl

end GMP.NearCapacity.Star

/-! # A full reverse greedy answer and the deficient increasing answer -/

namespace GMP.NearCapacity.Star

open Finset
variable {k t p : ℕ}

/-- Padding contributes its first label forwards and its last backwards. -/
def endpad (hp : 0 < p) (rev : Bool) : Fin p :=
  ⟨if rev then p-1 else 0,by split <;> omega⟩

private theorem block {x y : Id k t p} (ne : x ≠ y) {a b : Bool}
    (same : tip x a = tip y b) :
    ¬ (graph k t p).Feasible {label x,label y} :=
  fun h => ne ((valid _).mp h x y (mem_insert_self ..) (by simp) a b same)

private theorem earlier (g : Fin t) (i : Fin k) (j : Fin (k+1)) :
    (label (p:=p) (.inl (g,.inl i))).val < (label (p:=p) (.inl (g,.inr j))).val := by
  change i.val + (k+(k+1))*g.val < (k+j.val) + (k+(k+1))*g.val
  omega

private theorem belongsL (hp : 0 < p) (g : Fin t) (i : Fin k) (b : Bool) :
    label (.inl (g,.inl i)) ∈ choose k t (fun _ => b) (endpad hp b) ↔ b = false := by
  rw [chosen]
  cases b <;> simp [code,place,g.isLt.ne]

private theorem belongsR (hp : 0 < p) (g : Fin t) (j : Fin (k+1)) (b : Bool) :
    label (.inl (g,.inr j)) ∈ choose k t (fun _ => b) (endpad hp b) ↔ b = true := by
  rw [chosen]
  cases b <;> simp [code,place,g.isLt.ne]

private theorem belongsPad (k t : ℕ) (hp : 0 < p) (j : Fin p) (b : Bool) :
    label (.inr j) ∈ choose k t (fun _ => b) (endpad hp b) ↔ j = endpad hp b := by
  rw [chosen]
  simp [code,Fin.ext_iff]

theorem certified (t : ℕ) (hk : 0 < k) (hp : 0 < p) (rev : Bool) :
    Certificate (graph k t p) (choose k t (fun _ => rev) (endpad hp rev)) rev := by
  refine ⟨legal _ _,?_⟩
  intro q hq
  obtain ⟨x,rfl⟩ := (label (k:=k) (t:=t) (p:=p)).surjective q
  rcases x with ⟨g,i|i⟩ | j
  · rw [belongsL] at hq
    have : rev = true := by cases rev <;> simp_all
    subst rev
    let j : Fin (k+1) := i.castSucc
    refine ⟨label (.inl (g,.inr j)),(belongsR hp g j true).mpr rfl,?_,?_⟩
    · have := earlier (p:=p) g i j
      simp only [priority,ite_true]
      omega
    exact block (by simp) (a:=false) (b:=true)
      (addr_inj (by simp [tip_addr,code,place,j,g.isLt.ne]))
  · rw [belongsR] at hq
    have : rev = false := by cases rev <;> simp_all
    subst rev
    let j : Fin k := ⟨i.val-1,by omega⟩
    refine ⟨label (.inl (g,.inl j)),(belongsL hp g j false).mpr rfl,earlier g j i,?_⟩
    by_cases hz : i.val = 0
    · exact block (by simp) (a:=true) (b:=false)
        (addr_inj (by simp [tip_addr,code,place,j,hz,g.isLt.ne]))
    exact block (by simp) (a:=false) (b:=true)
      (addr_inj (by simp [tip_addr,code,place,j,g.isLt.ne]; omega))
  rw [belongsPad] at hq
  refine ⟨label (.inr (endpad hp rev)),(belongsPad k t hp _ rev).mpr rfl,?_,?_⟩
  · have ne : j.val ≠ (endpad hp rev).val := fun e => hq (Fin.ext e)
    have val (u : Fin p) :
        (label (k:=k) (t:=t) (.inr u)).val = t*(k+(k+1))+u.val := rfl
    simp only [priority,val,M]
    cases rev <;> simp [endpad] at ne ⊢ <;> omega
  exact block (by simpa using hq) (a:=false) (b:=false) rfl

theorem count (k t : ℕ) (b : Bool) (z : Fin p) :
    (choose k t (fun _ => b) z).card = 1 + t * (if b then k+1 else k) := by
  rw [sum_rows,pad_row,card_singleton]
  have h := sum_congr (s₁:=range t) rfl (fun g hg =>
    path_size (k:=k) (fun _ => b) z (mem_range.mp hg))
  rw [h,sum_const,card_range,smul_eq_mul]

theorem optimum (k t : ℕ) (z : Fin p) :
    (graph k t p).Maximum (choose k t (fun _ => true) z) := by
  refine ⟨legal _ _,?_⟩
  intro J hJ
  rw [sum_rows J,count]
  apply Nat.add_le_add (pad hJ)
  have h (g : ℕ) (hg : g ∈ range t) : (row J g).card ≤ k+1 :=
    (path (fun _ => last J (mem_range.mp hg))
      (fun _ => apart hJ (mem_range.mp hg))).1
  simpa using (sum_le_sum h)

end GMP.NearCapacity.Star

/-! # Every label and vertex survives the actual simplification -/

namespace GMP.NearCapacity.Star

open Finset
variable {k t p : ℕ}

private theorem tips_lt (x : Id k t p) :
    vertex (tip x false) < vertex (tip x true) := by
  rcases x with ⟨g,i⟩ | j
  · change place i + 0 + (2*k+2)*g.val < place i + 1 + (2*k+2)*g.val
    omega
  change t*(2*k+2)+0 < t*(2*k+2)+(j.val+1)
  omega

private theorem key_eq (x : Id k t p) :
    (graph k t p).key (label x) =
      ((0,(vertex (tip x false)).succ),(0,(vertex (tip x true)).succ)) := by
  have le : toLex ((0 : Fin (N k t p)),(vertex (tip x false)).succ) ≤
      toLex (0,(vertex (tip x true)).succ) := by
    simp [Prod.Lex.le_iff,(tips_lt x).le]
  have norm (v : Fin (t*(2*k+2)+(p+1))) : Instance.orient (0,v.succ) = (0,v.succ) := by
    simp [Instance.orient]
  simp only [Instance.key,Instance.canonical,Instance.slot,graph,Equiv.symm_apply_apply,
    norm,ite_eq_left le]

theorem retained (k t p : ℕ) : (graph k t p).retained = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨x,rfl⟩ := (label (k:=k) (t:=t) (p:=p)).surjective q
  rw [Instance.mem_retained]
  constructor
  · rw [Instance.usable,key_eq]
    exact ⟨(Fin.succ_ne_zero _).symm,(Fin.succ_ne_zero _).symm,fun e =>
      (tips_lt x).ne (Fin.succ_injective _ (congrArg Prod.snd e))⟩
  have inj : Function.Injective (fun q => (graph k t p).key q) := by
    intro r s eq
    obtain ⟨u,rfl⟩ := (label (k:=k) (t:=t) (p:=p)).surjective r
    obtain ⟨v,rfl⟩ := (label (k:=k) (t:=t) (p:=p)).surjective s
    change (graph k t p).key (label u) = (graph k t p).key (label v) at eq
    rw [key_eq,key_eq] at eq
    have same := congrArg (fun w => w.2.2) eq
    have stop := vertex.injective (Fin.succ_injective _ same)
    have coords := congrArg addr stop
    simp [tip_addr] at coords
    exact congrArg label (code_inj (Prod.ext coords.1 coords.2))
  exact inj ((graph k t p).key_representative _)

private theorem covers (hp : 0 < p) (w : Leaf k t p) :
    ∃ x : Id k t p, ∃ b, tip x b = w := by
  rcases w with ⟨g,r⟩ | j
  · by_cases last : r.val = 2*k+1
    · exact ⟨.inl (g,.inr ⟨k,by omega⟩),true,
        by simp [tip,place,Fin.ext_iff,last]⟩
    by_cases even : r.val % 2 = 0
    · exact ⟨.inl (g,.inr ⟨r.val/2,by omega⟩),false,
        by simp [tip,place,Fin.ext_iff]; omega⟩
    exact ⟨.inl (g,.inl ⟨r.val/2,by omega⟩),false,
      by simp [tip,place,Fin.ext_iff]; omega⟩
  cases j using Fin.cases with
  | zero => exact ⟨.inr ⟨0,hp⟩,false,rfl⟩
  | succ j => exact ⟨.inr j,true,rfl⟩

theorem active (k t : ℕ) (hp : 0 < p) : (graph k t p).active = univ := by
  have kept (x : Id k t p) : label x ∈ (graph k t p).retained := by simp [retained]
  apply eq_univ_of_forall
  intro v
  cases v using Fin.cases with
  | zero => exact (graph k t p).active_left (kept (.inr ⟨0,hp⟩)) false
  | succ i =>
    obtain ⟨w,rfl⟩ := (vertex (k:=k) (t:=t) (p:=p)).surjective i
    obtain ⟨x,b,rfl⟩ := covers hp w
    simpa [graph] using (graph k t p).active_right (kept x) b

theorem same_encoding {n m a b : ℕ} (G : Instance (Fin n) (Fin m))
    (H : Instance (Fin a) (Fin b)) (A : a = n) (B : b = m)
    (f : Fin a ↪o Fin n) (h : Fin b ↪o Fin m)
    (edge : ∀ e, G.edge (h e.1,e.2) = Prod.map f f (H.edge e)) :
    GMP.encode H = GMP.encode G := by
  subst a b
  have fixed {r : ℕ} (u : Fin r ↪o Fin r) : ⇑u = id := by
    have size : (univ : Finset (Fin r)).card = r := by simp
    exact (orderEmbOfFin_unique size (fun i => mem_univ (u i)) u.strictMono).trans
      (orderEmbOfFin_unique size (fun i => mem_univ (id i)) strictMono_id).symm
  have eq : G = H := by
    cases G
    cases H
    congr 1
    funext e
    simpa [fixed] using edge e
  rw [eq]

theorem unchanged (k t : ℕ) (hp : 0 < p) :
    GMP.encode (graph k t p).pack.reduced = GMP.encode (graph k t p) := by
  let G := graph k t p
  exact same_encoding G G.pack.reduced (by simp [G,active k t hp]) (by simp [G,retained])
    (G.active.orderEmbOfFin rfl) (G.retained.orderEmbOfFin rfl) G.pack.edge

end GMP.NearCapacity.Star

/-!
# The sharp batch example

Here x = 2k, ℓ = 2k+1, t = 2x-4 and p = 6 or 7 in the paper.
The scan and exchange results hold for more general parameters.
-/

namespace GMP.NearCapacity.Star

open Finset
open scoped symmDiff
variable {k t p : ℕ}

theorem passes (t : ℕ) (hk : 0 < k) (hp : 3 ≤ p) :
    let G := graph k t p
    let I := choose k t (fun _ => true) (endpad (by omega : 0 < p) true)
    let J := choose k t (fun _ => false) (endpad (by omega : 0 < p) false)
    (Screen.front.eval (GMP.encode G)).1 = ((GMP.encode G,GMP.mask I),false) ∧
    G.Maximum I ∧ I.card = 1 + t*(k+1) ∧
    (Greedy.run (GMP.encode G.pack.reduced)).1 = GMP.mask J ∧
    G.Feasible J ∧ J.card = 1 + t*k := by
  have pos : 0 < p := by omega
  have backward := (certified t hk pos true).decreasing
  have forward := (certified t hk pos false).increasing
  have high := count k t true (endpad pos true)
  have low := count k t false (endpad pos false)
  rw [high] at backward
  have no : Screen.full (N k t p) (M k t p) (1+t*(k+1)) = false := by
    simp only [Screen.full,N,M,Bool.or_eq_false_iff,decide_eq_false_iff_not]
    rw [Nat.mul_add t k (k+1)]
    rw [show t*(2*k+2) = 2*(t*(k+1)) by ring]
    omega
  rw [show (if true = true then k+1 else k) = k+1 by simp,no] at backward
  exact ⟨backward,optimum _ _ _,high,by rw [unchanged k t pos]; exact forward,
    legal _ _,low⟩

variable (D : ℕ → Bool) (z : Fin p)

private theorem rows_outside {g r : ℕ} (hr : r ≤ t) (ne : r ≠ g) :
    row (choose k t (Function.update D g true) z) r = row (choose k t D z) r := by
  rcases hr.eq_or_lt with e | lt
  · subst r
    rw [pad_row,pad_row]
  ext i
  rw [path_row _ _ lt,path_row _ _ lt,Function.update_of_ne ne]

/-- A remaining path gives a feasible exchange of the advertised length. -/
theorem finish {g : ℕ} (hg : g < t) (todo : D g = false) :
    let J := choose k t D z
    let I := choose k t (Function.update D g true) z
    (graph k t p).Feasible I ∧ I.card = J.card+1 ∧ (J ∆ I).card = 2*k+1 := by
  intro J I
  have same (r : ℕ) (hr : r ∈ (range t).erase g) : row I r = row J r :=
    rows_outside D z (mem_range.mp (mem_erase.mp hr).2).le (mem_erase.mp hr).1
  have pad_same : row I t = row J t := rows_outside D z le_rfl hg.ne.symm
  have split (U : Pick k t p) : U.card = (row U t).card +
      ((∑ r ∈ (range t).erase g, (row U r).card) + (row U g).card) := by
    rw [sum_erase_add _ (fun r => (row U r).card) (mem_range.mpr hg),← sum_rows]
  refine ⟨legal _ _,?_,?_⟩
  · have rest := sum_congr rfl (fun r hr => congrArg Finset.card (same r hr))
    rw [split I,split J,pad_same,rest]
    simp [I,J,path_size _ _ hg,todo,Nat.add_assoc]
  have flip : row J g ∆ row I g = range (2*k+1) := by
    ext i
    simp [mem_symmDiff,I,J,path_row _ _ hg,todo]
    omega
  have none : ∑ r ∈ (range t).erase g, (row (J ∆ I) r).card = 0 := by
    apply sum_eq_zero
    intro r hr
    rw [diff_rows,same _ hr]
    simp
  rw [split,none,diff_rows,diff_rows,pad_same,flip]
  simp

/-- Conversely, an improvement of at most this length finishes exactly
one such path. This includes arbitrary alternative selections on all
other groups and on the shared-spoke padding. -/
theorem shortest {I : Pick k t p} (feasible : (graph k t p).Feasible I)
    (larger : (choose k t D z).card < I.card)
    (small : (choose k t D z ∆ I).card ≤ 2*k+1) :
    ∃ g < t, D g = false ∧ I = choose k t (Function.update D g true) z ∧
      (choose k t D z ∆ I).card = 2*k+1 := by
  let J := choose k t D z
  have prior (r : ℕ) (hr : r ∈ range t) :
      (row J r).card = k+1 ∨
      (row J r).card = k ∧ ∀ i ≤ 2*k, i ∈ row J r ↔ i % 2 = 1 := by
    have lt := mem_range.mp hr
    cases e : D r
    · right
      exact ⟨by simp [J,path_size _ _ lt,e],fun i hi => by simp [J,path_row _ _ lt,e,hi]⟩
    left
    simp [J,path_size _ _ lt,e]
  have single : (row J t).card = 1 := by simp [J,pad_row]
  rw [sum_rows (choose k t D z),sum_rows I] at larger
  rw [sum_rows] at small
  simp only [diff_rows] at small
  obtain ⟨g,mem,was,now,_,eq,rest⟩ := one_group (range t) (row J) (row I) _ _ single
    (pad feasible) prior (fun r hr _ => last I (mem_range.mp hr))
    (fun r hr _ => apart feasible (mem_range.mp hr)) larger small
  have hg := mem_range.mp mem
  have todo : D g = false := by
    by_contra! no
    simp [J,path_size _ _ hg,no] at was
  have full := (path (fun _ => last I hg) (fun _ => apart feasible hg)).2 (by omega)
  have changed : I = choose k t (Function.update D g true) z := by
    have every (r : ℕ) (hr : r ≤ t) :
        row I r = row (choose k t (Function.update D g true) z) r := by
      by_cases same : r = g
      · subst r
        ext i
        simp only [path_row _ _ hg,Function.update_self,ite_true]
        exact ⟨fun hi => ⟨last I hg hi,(full i (last I hg hi)).mp hi⟩,
          fun hi => (full i hi.1).mpr hi.2⟩
      rw [rows_outside D z hr same]
      rcases hr.eq_or_lt with e|e
      · subst r
        exact eq.symm
      exact (rest r (mem_range.mpr e) same).symm
    ext q
    obtain ⟨x,rfl⟩ := (label (k:=k) (t:=t) (p:=p)).surjective q
    rw [← at_code,← at_code,every _ (group_le x)]
  exact ⟨g,hg,todo,changed,by rw [changed]; exact (finish D z hg todo).2.2⟩

/-- Parameters of the two adjacent examples. For p = 6 or p = 7 the
order of the graph is 2x² or 2x²+1. The last two equalities give
the sizes of the actual answers in the decreasing and increasing passes. -/
theorem dimensions (hk : 4 ≤ k) (p : ℕ) :
    let x := 2*k
    let t := 2*x-4
    N k t p + 6 = 2*x*x + p ∧ M k t p + 2*x = N k t p + 2 ∧
    1 + t*(k+1) + 3 = x*x ∧ 1 + t*k = (x-1)^2 := by
  intro x t
  have undo : t + 4 = 4*k := by dsimp [x,t]; omega
  have prod := congrArg (fun a => a*k) undo
  change (t+4)*k = 4*k*k at prod
  rw [Nat.add_mul] at prod
  have shift : (x-1)+1 = 2*k := Nat.sub_add_cancel (by dsimp [x]; omega)
  have sq : (x-1)^2 + 2*x = x*x + 1 := by
    have h : ((x-1)+1)^2 = x*x := by rw [shift,pow_two]
    rw [show ((x-1)+1)^2 = (x-1)^2 + 2*(x-1)+1 by ring] at h
    omega
  dsimp only [N,M,x] at sq ⊢
  rw [show t*(2*k+2) = 2*(t*k)+2*t by ring,
    show t*(k+(k+1)) = 2*(t*k)+t by ring,
    show t*(k+1) = t*k+t by ring,show 2*(2*k)*(2*k) = 8*(k*k) by ring,
    show 2*k*(2*k) = 4*(k*k) by ring]
  rw [show 2*k*(2*k) = 4*(k*k) by ring] at sq
  rw [Nat.mul_assoc] at prod
  omega

end GMP.NearCapacity.Star

