import GeneralMatching.Transport.Leaf

/-! 葉を一つ消すときの供給と流量の保存。 -/
namespace GM.Leaves
open WM WM.Root WM.BinaryNear WM.Near
open WM.Flow (Changes)
open Finset
noncomputable section

abbrev Bank := Trie.T ℝ
abbrev Mem := (Peel.Rows × Peel.Rows) × Save.Gains × Bank

def dummy (u v : ℕ) : Item := (0,u,v,0)

def beginAt (L : ℕ) (d : Changes) (l : ListE) : Mem :=
  ((Peel.load L l,Peel.load L (l.map swap)),Flow.applyAll (Chain.n L) .empty d,.empty)

def move (n : ℕ) (g : Save.Gains) (u v : ℕ) (x : ℝ) :=
  Save.addGain n (Save.addGain n g (Direct.left u) (0-x)) (Direct.right v) x

def post (L q : ℕ) (s : Mem) (u v : ℕ) (a : ℝ) : Mem :=
  ((Peel.edit false L s.1.1 (dummy u v),Peel.edit false L s.1.2 (dummy v u)),
    move (Chain.n L) s.2.1 u v a,Trie.put (2*L) s.2.2 (u*q+v,a))

def tick (L q : ℕ) (s : Mem) : Mem :=
  (Trie.summary s.1.1.2).elim
    ((Trie.summary s.1.2.2).elim s fun p =>
      post L q s p.2 p.1 (0-Gain.price (Chain.n L) s.2.1 (Direct.right p.1)))
    fun p => post L q s p.1 p.2 (Gain.price (Chain.n L) s.2.1 (Direct.left p.1))

def solve (L q : ℕ) (d : Changes) (l : ListE) : Bank :=
  (l.foldl (fun s _ => tick L q s) (beginAt L d l)).2.2

def val (L q : ℕ) (g : Bank) (e : Item) := Trie.price (2*L) g (address q e)

structure Active (L q U : ℕ) (b : ListE) (x : Item → ℕ) (s : Mem) (l : ListE) : Prop where
  sub : l ⊆ b
  nd : l.Nodup
  free : Free l
  left : Peel.Rep L s.1.1 l
  right : Peel.Rep L s.1.2 (l.map swap)
  gain : ∀ z, FlowLP.cost l.toFinset x (gap z) = (U:ℝ)*Flow.gain (Chain.n L) s.2.1 z
  written : ∀ i ∈ b, i ∉ l → val L q s.2.2 i = Trans.normalized U x i

variable {L q U : ℕ} {d : Changes} {b l : ListE} {x : Item → ℕ}
   {e : Item} {s : Mem}

theorem separate (u v : ℕ) : Direct.left u ≠ Direct.right v := by
  unfold Direct.left Direct.right
  omega

theorem fits (h : Trans.Data L q U d b) (he : e ∈ b) : src e < 2^L ∧ dst e < 2^L := by
  have := h.size
  have := h.limits _ he
  omega

theorem begin_active (h : Trans.Data L q U d b) (sub : l ⊆ b) (nd : l.Nodup)
    (free : Free l) (hx : Trans.Bal U d l x) (write : ∀ i ∈ b, i ∉ l → x i = 0) :
    Active L q U b x (beginAt L d l) l := by
  refine ⟨sub,nd,free,Peel.loaded ?_,Peel.loaded ?_,?_,?_⟩
  · exact fun _ hi => (fits h (sub hi)).1
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (fits h (sub hj)).2
  · intro z
    have nil : Flow.gain (Chain.n L) .empty z = 0 := by
      simp [Flow.gain,Scale.dot,Gain.price,Trie.price,Trie.lookup]
    simp only [beginAt,Flow.plus_all h.legal,nil,zero_add]
    exact hx z
  · intro i hi hn
    simp [val,Trie.price,Trie.lookup,beginAt,Trans.normalized,write _ hi hn]

def point (u i : ℕ) : ℝ := if i=u then 1 else 0

theorem at_point {n u : ℕ} (hu : u < 2^n) (g : Save.Gains) :
    Flow.gain n g (point u) = Gain.price n g u := by
  simp [Flow.gain,Scale.dot,point,ite_mul,hu]

theorem local_gain (h : Active L q U b x s l) (he : e ∈ l) (v : ℕ) (hv : v < 2^(Chain.n L))
    (leaf : ∀ i ∈ l, i ≠ e → gap (point v) i = 0) :
    (x e:ℝ) * gap (point v) e = (U:ℝ) * Gain.price (Chain.n L) s.2.1 v := by
  rw [← at_point hv,← h.gain,FlowLP.cost]
  symm
  exact sum_eq_single_of_mem e (List.mem_toFinset.mpr he)
    (fun i hi ne => by rw [leaf i (List.mem_toFinset.mp hi) ne, mul_zero])

theorem wide (h : Trans.Data L q U d b) (large : 1 ≤ L) (he : e ∈ b) :
    front e < 2^(Chain.n L) ∧ back e < 2^(Chain.n L) := by
  have bound := Nat.pow_le_pow_right (n:=2) (by omega)
    (show L+1 ≤ Chain.n L by unfold Chain.n; omega)
  exact ⟨(h.inside _ he).1.trans_le bound,(h.inside _ he).2.trans_le bound⟩

theorem left_amount (data : Trans.Data L q U d b) (large : 1 ≤ L)
    (h : Active L q U b x s l) (he : e ∈ l) (leaf : Peel.single l e) :
    Gain.price (Chain.n L) s.2.1 (front e) = Trans.normalized U x e := by
  have hh := local_gain h he (front e) (wide data large (h.sub he)).1 (by
    intro i hi hn
    have diff : Direct.left (src i) ≠ Direct.left (src e) := by
      intro eq
      unfold Direct.left at eq
      exact hn (leaf _ hi (by omega))
    simp [gap,point,front,back,diff,Ne.symm (separate (src e) (dst i))])
  simp only [gap,point,front,back,if_true,if_neg (Ne.symm (separate _ _)),sub_zero,mul_one] at hh
  exact (eq_div_iff (by exact_mod_cast data.pos.ne' : (U:ℝ) ≠ 0)).mpr
    ((mul_comm _ _).trans hh.symm)

theorem right_amount (data : Trans.Data L q U d b) (large : 1 ≤ L)
    (h : Active L q U b x s l) (he : e ∈ l) (leaf : Peel.single (l.map swap) (swap e)) :
    0-Gain.price (Chain.n L) s.2.1 (back e) = Trans.normalized U x e := by
  have hh := local_gain h he (back e) (wide data large (h.sub he)).2 (by
    intro i hi hn
    have diff : Direct.right (dst i) ≠ Direct.right (dst e) := by
      intro eq
      unfold Direct.right at eq
      have eq' : swap i = swap e :=
        leaf _ (List.mem_map_of_mem hi) (show dst i = dst e by omega)
      exact hn (congrArg swap eq')
    simp [gap,point,front,back,diff,separate])
  simp only [gap,point,front,back,if_true,if_neg (separate _ _)] at hh
  apply (eq_div_iff (by exact_mod_cast data.pos.ne' : (U:ℝ) ≠ 0)).mpr
  unfold back
  linarith only [hh]

end
end GM.Leaves
