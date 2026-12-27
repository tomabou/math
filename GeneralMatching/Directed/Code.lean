import GeneralMatching.Directed.Optimal

/-! 一般の有向輸送を定数倍の大きさの二部輸送へ変換するコード。 -/
namespace GM.Directed
open WM WM.Root WM.Machine WM.Machine.Code
open WM.Flow (Changes)
noncomputable section

abbrev Task := ℕ × ℕ × Changes × Arcs
abbrev Result := ℝ × Leaves.Bank

def solve (t : Near.Plan) (i : Task) : Result :=
  (unit i.2.1,Trans.pair t ((i.1,i.2.1,changes i.2.1 i.2.2.1 i.2.2.2,rows i.2.2.2),
      bank i.1 i.2.1 i.2.2.2))

def read (L q : ℕ) (r : Result) (i : Arc) := r.1 * Leaves.val L q r.2 (used i)

namespace P

def spare : Code ℝ Directed.spare :=
  ((nat 2).binary arg.fst .mulI).pair (arg.fst.pair (arg.snd.fst.pair (atom .zero)))
def used : Code ℝ Directed.used :=
  (((nat 2).binary arg.fst .mulI).binary (atom .oneI) .plusI).pair
    (arg.fst.pair (arg.snd.snd.fst.pair arg.snd.snd.snd.fst))
def rows : Code ℝ Directed.rows :=
  arg.flatMap ((arg.snd.seq spare).binary ((arg.snd.seq used).binary (atom .nil) .cons) .cons)
def base : Code ℝ Directed.base :=
  arg.flatMap (((arg.snd.fst.seq Direct.P.left).pair (atom .one)).binary
    (((arg.snd.snd.fst.seq Direct.P.right).pair ((atom .zero).binary (atom .one) .minus)).binary
      (atom .nil) .cons) .cons)

def unit : Code ℝ Directed.unit := toWeight.binary toWeight .times

def distribute : Code ℝ (fun i : ℝ × Changes => i.2.map fun a => (Direct.right a.1,a.2/i.1)) :=
  arg.snd.map ((arg.snd.fst.seq Direct.P.right).pair
    (arg.snd.snd.binary arg.fst.fst (.quotient (div_zero (G₀:=ℝ)))))

def changes : Code ℝ (fun i : (ℕ × Changes × Arcs) × ℝ =>
    Directed.base i.1.2.2 ++ i.1.2.1.map fun j => (Direct.right j.1,j.2/i.2)) :=
  (arg.fst.snd.snd.seq base).append ((arg.snd.pair arg.fst.snd.fst).seq distribute)

def costs : Code ℝ (fun i : ℕ × Arcs =>
    i.2.map fun e => (address i.1 (Directed.used e),Directed.second e)) :=
  arg.snd.map (((arg.fst.fst.pair (arg.snd.seq used)).seq Root.P.address).pair arg.snd.snd.snd.snd.snd)

def bank : Code ℝ (fun i : ℕ × ℕ × Arcs => Directed.bank i.1 i.2.1 i.2.2) :=
  (((nat 2).binary arg.fst .mulI).pair (arg.snd.seq costs)).seq Trie.P.table

def solve (t : Near.Plan) : Code ℝ (Directed.solve t) :=
  (arg.snd.fst.seq unit).extend
    (let L := arg.fst.fst
     let q := arg.fst.snd.fst
     let l := arg.fst.snd.snd.snd
     let d := (arg.fst.snd.pair arg.snd).seq changes
     let i := L.pair (q.pair (d.pair (l.seq rows)))
     arg.snd.pair ((i.pair ((L.pair (q.pair l)).seq bank)).seq (Trans.P.pair t)))

def read : Code ℝ (fun i : (ℕ × ℕ) × Result × Arc => Directed.read i.1.1 i.1.2 i.2.1 i.2.2) :=
  arg.snd.fst.fst.binary
    ((arg.fst.pair (arg.snd.fst.snd.pair (arg.snd.snd.seq used))).seq Trans.P.value) .times

theorem used_time (i : Arc) : used.time i ≤ 65 := by
  unfold used
  scalar_time; rw [nat_time]; omega

theorem rows_time (l : Arcs) : rows.time l ≤ 270*l.length+10 := by
  unfold rows
  apply le_trans (flatMap_le _ _ _ 140 2 ?_)
  · scalar_time; omega
  · intro e _
    refine ⟨?_,le_rfl⟩
    unfold spare used
    scalar_time; simp only [nat_time]; omega

theorem base_time (l : Arcs) : base.time l ≤ 270*l.length+10 := by
  unfold base
  apply le_trans (flatMap_le _ _ _ 140 2 ?_)
  · scalar_time; omega
  · intro i _
    refine ⟨?_,le_rfl⟩
    unfold Direct.P.right Direct.P.left
    scalar_time; simp only [nat_time]; omega

theorem distribute_time (r : ℝ) (d : Changes) : distribute.time (r,d) ≤ 150*d.length+20 := by
  unfold distribute
  apply le_trans (map_le _ _ _ 100 ?_)
  · scalar_time; omega
  · intro i _
    unfold Direct.P.right Direct.P.left
    scalar_time; rw [nat_time]; omega

theorem changes_time (q : ℕ) (d : Changes) (l : Arcs) :
    changes.time ((q,d,l),Directed.unit q) ≤ 400*l.length+150*d.length+100 := by
  have hl : (Directed.base l).length = 2*l.length := by
    simpa only [Directed.changes,List.append_nil,List.map_nil,List.length_nil,Nat.add_zero]
      using changes_length q [] l
  have := base_time l
  have := distribute_time (Directed.unit q) d
  unfold changes
  apply le_trans (append_le _ _ _)
  scalar_time; rw [hl]; omega

theorem costs_time (q : ℕ) (l : Arcs) : costs.time (q,l) ≤ 210*l.length+20 := by
  unfold costs
  apply le_trans (map_le _ _ _ 160 ?_)
  · scalar_time; omega
  · intro i _
    have := used_time i
    unfold Root.P.address
    scalar_time; omega

theorem bank_time (L q : ℕ) (l : Arcs) : bank.time (L,q,l) ≤ (462*L+320)*l.length+80 := by
  have := costs_time q l
  have ht := Trie.P.table_time (W:=ℝ) (2*L)
    (l.map fun i => (address q (Directed.used i),Directed.second i))
  rw [List.length_map] at ht
  unfold bank
  scalar_time; rw [nat_time]
  ring_nf at ht ⊢
  omega

theorem unit_time (q : ℕ) : unit.time q ≤ 28*q+30 := by
  have := toWeight_time (W:=ℝ) q
  unfold unit
  scalar_time; omega

theorem read_time (L q : ℕ) (r : Result) (i : Arc) : read.time ((L,q),r,i) ≤ 302*L+320 := by
  have := used_time i
  have := Trans.P.value_time L q r.2 (Directed.used i)
  unfold read
  scalar_time; omega

theorem solve_time (t : Near.Plan) (L q : ℕ) (d : Changes) (l : Arcs) :
    (solve t).time (L,q,d,l) ≤
      (Trans.P.pair t).time ((L,q,Directed.changes q d l,Directed.rows l),Directed.bank L q l) +
      (462*L+1100)*l.length+150*d.length+28*q+400 := by
  have := rows_time l
  have := unit_time q
  have := changes_time q d l
  have := bank_time L q l
  unfold solve
  scalar_time
  simp only [Directed.changes,Nat.add_mul] at *
  omega

end P

def fee (t : Near.Plan) (L : ℕ) :=
  Trans.pairFee t L + (462*L+1300)*2^L+400

theorem fee_bound (t : Near.Plan) : Growth.Bound t.D t.degree (fee t) := by
  have hz := (((Growth.Bound.log t.D).times 462).plus 1300).mul (Chain.pow_bound t.Dpos)
  exact (((Trans.pair_bound t).add hz).plus 400).cast (by unfold Near.Plan.degree; omega)

theorem solve_spec {t : Near.Plan} {L q : ℕ} {d : Changes} {l : Arcs}
    (good : Near.Good t L) (big : 4*q ≤ 2^L) (h : Ready q d l) :
    (∃ x, Best d l x ∧ ∀ i ∈ l, read L q (solve t (L,q,d,l)) i = x i) ∧
      (P.solve t).time (L,q,d,l) ≤ fee t L := by
  have large : 1 ≤ L := by have := good.large; omega
  obtain ⟨⟨y,hy,ans⟩,ht⟩ := Trans.pair_spec good (h.data big large) (bank L q l)
  refine ⟨⟨_,h.lift big large hy,?_⟩,?_⟩
  · intro i hi
    have nz : ((q^2:ℕ):ℝ) ≠ 0 := by have := h.pos; positivity
    simp only [read,solve,ans _ (used_mem hi),Trans.normalized,unit_eq,pull,mul_div_cancel₀ _ nz]
  · apply (P.solve_time ..).trans
    have lim := Nat.mul_le_mul_left (462*L+1100) (h.count.trans (show q ≤ 2^L by omega))
    have := h.size
    unfold fee
    simp only [Nat.add_mul] at lim ⊢
    omega

end
end GM.Directed
