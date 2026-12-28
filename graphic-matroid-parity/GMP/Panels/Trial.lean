import GMP.Panels.Arena

/-!
# One recorded trial on an evolving board
-/

namespace GMP.Panels.Stack.Arena

open GMP.Cost Colors Dispatch

variable {S X : Type} {n : ℕ} {D : Backend S} {G : Arena D X n}
  {x : X} {u : Front (Fin n)} {w : Work S} {i j : Fin n}

theorem Law.test (law : G.Law) (ready : G.Present x u w) (free : 0 < G.fuel x) (m : Mask)
    (root : G.central i j) :
    G.Tested x u w m i j
      (trial D ((w,G.labels,m),G.height,i.val,j.val)) := by
  obtain ⟨ht,reach⟩ := law.root _ ready.good _ _ root
  have space : (G.board x).level i < w.2.size := ht ▸ ready.space
  have result := ask_spec (law.access x ready.good) ready.fit ready.accurate reach space
  rw [ht] at result
  obtain ⟨v,fit,valid,len,out,paid⟩ := result
  let z := ask D.service (w,G.height,i.val,j.val)
  have current : G.Present x v z.1.1 :=
    ⟨ready.good,fit,valid,len.symm ▸ ready.space⟩
  have tariff := law.rate_le x ready.good
  change Reports (G.board x) i j z.1.1.2 z.1.2 at out
  change z.2 + G.account x v z.1.1 ≤ G.account x u w +
    (rate (G.catalog x)+22) + if z.1.2 then rate (G.catalog x)*(G.board x).level i else 0 at paid
  cases signal : z.1.2 with
  | false =>
    rw [trial_no D _ _ _ signal]
    rw [signal,ite_eq_right_of_eq_false _ _ (by decide)] at paid
    rw [signal] at out
    refine ⟨x,v,current,rfl,.no out,?_⟩
    change z.2+2+G.account x v z.1.1 ≤ G.account x u w + _ + 0
    omega
  | true =>
    rw [signal] at out
    rw [signal,ht,ite_eq_left rfl] at paid
    change ∃ path, (G.board x).Route i j path ∧ Stored z.1.1.2 ((i,j)::path) at out
    obtain ⟨path,existsPath,stored⟩ := out
    obtain ⟨y,v',p,next,step,len,record,miss,spent⟩ :=
      law.commit _ _ _ current free _ _ root _ existsPath stored
    rw [trial_yes D _ _ _ signal,winner_eq D _ _ _ record len]
    refine ⟨y,v',next,rfl,.yes step miss,?_⟩
    let t := D.commit.run (z.1.1,G.height)
    change t.2 + G.account y v' t.1 ≤ G.account x v z.1.1 + G.fee at spent
    change z.2 + (t.2+4+23*(G.height+1)) + 2 + G.account y v' t.1 ≤
      G.account x u w + _ + G.success
    have upper := Nat.mul_le_mul_right G.height tariff
    unfold success
    omega

end GMP.Panels.Stack.Arena
