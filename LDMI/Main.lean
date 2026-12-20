import LDMI.Interface
import LDMI.Uniform

/-!
# 重み付き線形デルタマトロイド交差

下の二つの定数は、添字数、表現体、重みの体、入力値のすべてに共通。
実行列の長さと返り値は同じ実行から得る。空間の上界には入力も含む。
-/
namespace LDMI

def timeConstant : ℕ := 1500000 * 312^5
def spaceConstant : ℕ := (28 + 1500000) * 312^3

/-- 符号付き重み、ツイスト、射影を許す決定的アルゴリズム。
n は公開点数、x と y は各側の射影用添字数。いずれも零でよい。
命令、分岐、添字のタグ、走査長の式は共通で、各走査の長さは 312N 以下。
すべての入力に一意な有限実行が存在し、操作列を保持しない評価値は
同じ実行の返り値、列長、同時確保語数と一致する。
二行列が交代行列なら、成功時には最大重みの集合と両側の証人を返し、
失敗時には実行可能な三つ組が存在しない。標数 2 も含む。 -/
theorem weighted_ldmi :
    ∃ A : Algorithm, ∃ C : Control, A = solver ∧
      ∀ (K W : Type) [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
        (zero : K → Bool) (hz : ZeroOracle zero) (n x y : ℕ) (I : Instance n x y K W),
        let p := (A K W zero hz n x y).2
        let N := inputSize n x y
        p.control = C ∧ p.nodes ≤ 1500000 ∧ p.short ⟨n,x,y⟩ (312 * N) ∧
        (∃! r, p.Exec I r) ∧
        ∀ r, p.Exec I r →
          p.run I = r.count ∧
          (I.Good → I.Spec r.value) ∧
          r.trace.length ≤ timeConstant * N^5 ∧
          inputWords K W n x y + r.peak ≤ spaceConstant * N^3 := by
  obtain ⟨C,fixed⟩ := commonControl
  refine ⟨solver,C,rfl,?_⟩
  intro K W _ _ _ _ zero hz n x y I
  letI := hz.equality
  let q := program K W n x y
  let p := (solver K W zero hz n x y).2
  have e := cast_bounds (compatible W hz) q.code ⟨n,x,y⟩ (312 * inputSize n x y)
  have uniform : p.control = C :=
    e.2.2.2.2.trans (q.control_eq.trans (fixed K W n x y))
  refine ⟨uniform,e.2.2.1.le.trans q.nodes,e.2.2.2.1.mpr q.short,p.total I,?_⟩
  intro r hr
  obtain ⟨out,t,s⟩ := Code.limits hr
  refine ⟨Code.run_eq hr,?_,?_,?_⟩
  · intro h
    rw [out]
    exact compute_spec I h
  · have h := t.trans (e.1.le.trans q.work)
    simpa only [Scale.cap,Scale.size,Dimensions.limit,scale,timeConstant,Nat.mul_pow,Nat.mul_assoc] using h
  · have h := s.trans (e.2.1.le.trans q.memory)
    have both := Nat.add_le_add (inputWords_bound K W n x y) h
    change inputWords K W n x y + r.peak ≤
      (scale K W n x y).cap 3 28 + (scale K W n x y).cap 3 1500000 at both
    simpa only [Scale.cap,Scale.size,Dimensions.limit,scale,spaceConstant,← Nat.add_mul,Nat.mul_pow,Nat.mul_assoc] using both

end LDMI
