import GeneralMatching

/-!
# 公開された主定理を利用する例

全入力に共通のプログラムを一つ選ぶ。初期作業領域を任意に固定したまま
二つの乱数列の有限接頭辞を一様に選んだ平均を評価する。各実行で得る
有理数の解と算術記録を、その実行の出力・時間と結びつける。
-/
namespace Consumer
open GM GM.Bits GM.Fresh
open scoped BigOperators

theorem one_run {ε : ℝ} (he : 0 < ε) :
    ∃ (f : WM.Machine.Effect Memory Input Output) (P : WM.Machine.Cmd ℝ f) (C : ℝ) (K : ℕ),
      0 < C ∧ 0 < K ∧
      ∀ (I : RationalGraph) (s : Scratch),
        let G := embed I
        let B := inputBits I
        let run := fun a b => P.run G.input (state s a b)
        (𝔼 t : Prefixes G, ((run (streamOf t.1) (streamOf t.2)).time : ℝ)) ≤
          C * (1 + (I.edges.length:ℝ) * (I.n:ℝ)^(1/2+ε)) ∧
        ∀ a b : Stream,
          let y := run a b
          let T := y.time
          let L := P.trace G.input (state s a b)
          ∃ (s' : Scratch) (z : RationalOutput) (Z : List ℚ),
            y.val = (liftAnswers z, state s' a b) ∧
            Correct G y.val.1 ∧
            (z.1 = none ↔ ¬∃ M, PerfectQ I M) ∧
            (∀ M, z.1 = some M → PerfectQ I M ∧
              ∀ N, PerfectQ I N → WM.total WM.wt M ≤ WM.total WM.wt N) ∧
            MatchingQ I z.2 ∧
            (∀ N, MatchingQ I N → WM.total WM.wt N ≤ WM.total WM.wt z.2) ∧
            outputBits z ≤ 4*B ∧
            (T:ℝ) ≤ C * (1 + (I.edges.length:ℝ) * (I.n:ℝ)^(1+ε)) ∧
            T^10 ≤ K*(I.edges.length+1)^21 ∧
            L.length ≤ 3*T ∧
            L = Z.map (fun q : ℚ => (q:ℝ)) ∧
            Z.length ≤ 3*T ∧
            (∀ q ∈ Z, bitLength q ≤ K*(B+1)^19) ∧
            (Z.map bitLength).sum ≤ K*(B+1)^21 := by
  -- これ以降は主定理の仕様のみを使い、プログラムの内部定義を展開しない。
  have programs : ∃ (f : WM.Machine.Effect Memory Input Output) (P : WM.Machine.Cmd ℝ f)
      (C : ℝ) (K : ℕ), 0 < C ∧ 0 < K ∧ StronglyPolynomial ε C K P := by
    obtain ⟨p,H,C,K,hC,hK,h⟩ := GM.main he
    exact ⟨_,GM.program p H,C,K,hC,hK,h⟩
  obtain ⟨f,P,C,K,hC,hK,h⟩ := programs
  refine ⟨f,P,C,K,hC,hK,?_⟩
  intro I s G B run
  have hm : G.m = I.edges.length := by
    change (I.edges.map WM.Bits.embedEdge).length = _
    exact List.length_map _
  obtain ⟨path,mean⟩ := h.execution G
  constructor
  -- 任意の初期作業領域での時間は、有限接頭辞ごとに標準の実行時間と一致する。
  · rw [← hm]
    apply le_trans _ mean
    apply le_of_eq
    apply Finset.expect_congr rfl
    intro t _
    obtain ⟨_,_,_,e,_,_,same⟩ := path (streamOf t.1) (streamOf t.2) s
    obtain ⟨_,_,_,e',_,_,same'⟩ := path (streamOf t.1) (streamOf t.2) default
    have eq := congrArg Prod.snd (same.trans same'.symm)
    exact congrArg (fun n : ℕ => (n:ℝ)) ((congrArg WM.Machine.Run.time e).trans
      (eq.trans (congrArg WM.Machine.Run.time e').symm))
  · intro a b y T L
    obtain ⟨x,s',k,e,hx,hk,_⟩ := path a b s
    have val : y.val = (x,state s' a b) := congrArg WM.Machine.Run.val e
    have last := congrArg Prod.snd val
    have ticks : T = k := congrArg WM.Machine.Run.time e
    obtain ⟨z,lift,⟨noneQ,minQ,matchingQ,maxQ⟩,out⟩ := h.output I s a b
    obtain ⟨Z,all,each,total⟩ := h.intermediate I a b
    obtain ⟨trace,len⟩ := all s
    refine ⟨s',z,Z,Prod.ext lift.symm last,?_,noneQ,minQ,matchingQ,maxQ,
      out,?_,?_,(h.trace G s a b).1,trace,len,each,total⟩
    · rw [val]
      exact hx
    · rw [ticks,← hm]
      exact hk
    · rw [← hm]
      exact h.edgeBound G s a b

#print axioms one_run
end Consumer

/-!
# The numerical trace in Section 9.1

This small example exercises the same evaluator and trace as the main
algorithm. The input address is computed from projections. The example
can therefore be checked without evaluating a complete matching instance.
-/
open WM.Machine
open GM.Bits
namespace TraceExample
noncomputable section

/-- The inputs are two vertex indices u,v and the normalized vertex count N.
The context is ((u,N),v). Each operation below is a constructor of the
costed pseudocode. -/
def addr : Code ℝ (fun z : (ℕ × ℕ) × ℕ => z.1.1 * z.1.2 + z.2) :=
  .seq (.pair (.seq (.atom .left) (.atom .mulI)) (.atom .right)) (.atom .plusI)

def access : Cmd ℝ (fun (z : (ℕ × ℕ) × ℕ) (s : Buffer ℚ) => (s (z.1.1 * z.1.2 + z.2), s)) :=
  .seq (.pure addr) .read

def nums : List ℚ := [2,6,12,12,4,16,16]

/-- The same read returns the designated element of an arbitrary buffer,
costs 13 elementary operations and records seven numbers totaling 40 bits. -/
theorem illustration (s : Buffer ℚ) :
    (access.run ((2,6),4) s).val = (s 16,s) ∧
    (access.run ((2,6),4) s).time = 13 ∧
    access.trace ((2,6),4) s = nums.map (fun q => (q:ℝ)) ∧
    nums.map bitLength = [4,5,6,6,5,7,7] ∧
    (nums.map bitLength).sum = 40 := by
  refine ⟨rfl,rfl,?_,by decide,by decide⟩
  norm_num [access,addr,Cmd.trace,Code.trace,Code.run,Cmd.run,Op.eval,Op.scalars,nums]

#print axioms illustration
end
end TraceExample
