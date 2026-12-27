import GeneralMatching.Step.AccessCode

/-! 乱数を見る前に決まる目的関数。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {p : Indices} {a : Bits} {b : Reals} {c r z : ℕ → Money}


def earn (n : ℕ) (v : Reals) (scale : ℝ) (i : ℕ) :=
  (auxId i,scale - Trie.price n v i)

def debit (n : ℕ) (p : Indices) (scale : ℝ) (i : ℕ) := (priorId n p i,0-scale)

def target (n : ℕ) (s : Access) (l : Listing) (scale : ℝ) : Twin.Objective :=
  s.2.2.2.map (earn n s.2.2.1 scale) ++
    (numbered l).map (fun i => (varId i,scale)) ++
    (numbered l).map (debit n s.1 scale)

theorem target_ok {s : Access} (a : Tables n F N t s) (h : Ordered F K l) (sm : Short n F.I) :
    Target F D (weight F N t) (target n s l D) := by
  refine ⟨_,_,_,?_,?_,?_,rfl⟩
  · apply a.roots.map_eq
    intro i hi
    rw [earn,id_eq,a.weight (F.roots hi)]; rfl
  · exact h.keys.map (fun i => (varId i,(D:ℝ)))
  · apply h.keys.map_eq
    intro i hi
    rw [debit,id_eq,priorId_eq a.parent sm hi,zero_sub]; rfl

end
end GM

namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def earn : Code ℝ (fun x : (ℕ × Reals × ℝ) × ℕ => GM.earn x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  (arg.snd.seq auxId).pair (arg.fst.snd.snd.binary
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq Trie.P.price) .minus)

def debit : Code ℝ (fun x : (ℕ × Indices × ℝ) × ℕ => GM.debit x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq priorId).pair
    ((atom .zero).binary arg.fst.snd.snd .minus)

def credit : Code ℝ (fun x : ℝ × ℕ => (Move.varId x.2,x.1)) :=
  (arg.snd.seq varId).pair arg.fst

abbrev PlanIn := ℕ × Access × Listing × ℝ

def gains : Code ℝ (fun x : PlanIn => x.2.1.2.2.2.map (GM.earn x.1 x.2.1.2.2.1 x.2.2.2)) :=
  let a := arg.snd.fst.snd.snd
  ((arg.fst.pair (a.fst.pair arg.snd.snd.snd)).pair a.snd).seq (each earn)

def positive : Code ℝ (fun x : PlanIn => (GM.numbered x.2.2.1).map
    fun i => (Move.varId i,x.2.2.2)) :=
  (arg.snd.snd.snd.pair (arg.snd.snd.fst.seq numbered)).seq (each credit)

def negative : Code ℝ (fun x : PlanIn => (GM.numbered x.2.2.1).map
    (GM.debit x.1 x.2.1.1 x.2.2.2)) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd.snd)).pair
    (arg.snd.snd.fst.seq numbered)).seq (each debit)

def target : Code ℝ (fun x : PlanIn => GM.target x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (gains.append positive).append negative

theorem earn_time (n : ℕ) (v : Reals) (d : ℝ) (i : ℕ) :
    earn.time ((n,v,d),i) ≤ 151*n+130 := by
  have := auxId_time i
  have := Trie.P.price_time (W:=ℝ) n v i
  unfold earn; scalar_time; omega

theorem debit_time (n : ℕ) (p : Indices) (d : ℝ) (i : ℕ) :
    debit.time ((n,p,d),i) ≤ 302*n+190 := by
  have := priorId_time n p i
  unfold debit; scalar_time; omega

theorem credit_time (d : ℝ) (i : ℕ) : credit.time (d,i) ≤ 32 := by
  have := varId_time i
  unfold credit; scalar_time; omega

theorem target_time (n : ℕ) (s : Access) (l : Listing) (d : ℝ) :
    target.time (n,s,l,d) ≤ (302*n+550)*l.length+(151*n+270)*s.2.2.2.length+180 := by
  have h := each_time earn (n,s.2.2.1,d) s.2.2.2 (151*n+130)
    (fun _ _ => earn_time _ _ _ _)
  have g := each_time credit d (GM.numbered l) 32 (fun _ _ => credit_time _ _)
  have f := each_time debit (n,s.1,d) (GM.numbered l) (302*n+190)
    (fun _ _ => debit_time _ _ _ _)
  have := numbered_time l
  have a := append_le gains positive (n,s,l,d)
  have b := append_le (gains.append positive) negative (n,s,l,d)
  unfold target
  apply b.trans
  simp only [gains,positive,negative,arg,fst,snd,time_seq,time_atom,time_pair,Op.steps,
    GM.numbered,List.length_append,List.length_map,Nat.add_mul] at *
  omega

end
end GM.P

