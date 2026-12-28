import GMP.Strict.Charge
import GMP.Locality.Change

/-!
# One guarded solver and one physical trace

The upper bound, the subsequence of actual checked endpoint reads,
and the lower bound all refer to the same execution. This uses the
actual guaranteed scan and its continuation. No layout derivation
is assumed for the continuation.
-/

namespace GMP.Execution.Strict

open List Expansion Locality

/-- The four loads from the endpoints of one label are included in
the old 18-event block. The new block additionally contains four
length loads for the access guards. -/
structure Outcome (p : GraphicCode) (C : ℝ) {n m : ℕ} {a : Array ℕ}
    (h : Endpoints.Valid n m a) (z : Log (Array Bool)) : Prop where
  run : p.Safe (n,a) z
  length : z.1.size = m
  optimal :
    let G := Endpoints.graph h
    let J := GMP.decode m z.1
    ¬G.HasCycle (Instance.positions J) ∧
      ∀ K, ¬G.HasCycle (Instance.positions K) → K.card ≤ J.card
  price : (z.2.length : ℝ) ≤ C*allowance n m
  extra : ∀ v e q : ℕ, q ≤ v*visits p.base (n,a) + e*z.2.length →
    ((z.2.length+q : ℕ) : ℝ) ≤
      (C + ((v*nodes p.base+e : ℕ) : ℝ)*(C+1))*allowance n m
  checked : blocks m <+ z.2
  original : First.pass a m <+ z.2
  loads : 8*m ≤ z.2.count .load
  observed : ∀ t, Screen.probe (n,a) = some t → t.1 = z.1
  sensitive : (Endpoints.graph h).Feasible Finset.univ →
    ∀ i, i < 4*m → ∃ (b : Array ℕ) (u : Log (Array Bool)),
      Endpoints.Valid n m b ∧ (∀ j, j ≠ i → a[j]? = b[j]?) ∧ p.Safe (n,b) u ∧ z.1 ≠ u.1

def Statement : Prop :=
  Bounded.Library (ZMod 2) ∧
    ∃ p : GraphicCode, Constants.literals p = [] ∧ p.noFill = true ∧
      (∀ x, p.Defined x ∧ ∃! z, p.Safe x z) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
          ∃! z : Log (Array Bool), Outcome p C h z

theorem Statement.safe (h : Statement) : SafeAccessStatement := by
  obtain ⟨lib,p,lit,rows,checked,C,pos,solve⟩ := h
  refine ⟨lib,p,lit,rows,checked,C,pos,?_⟩
  intro n m a valid
  obtain ⟨z,t,_⟩ := solve n m a valid
  exact ⟨z,⟨t.run,t.length,t.optimal,t.price,t.extra⟩,
    fun _ r => (checked (n,a)).2.unique r.1 t.run⟩

private theorem forcing {n m : ℕ} {a : Array ℕ} {p : GraphicCode} {z : Log (Array Bool)}
    (win : ∀ G : Instance (Fin n) (Fin m), G.Maximum (GMP.decode m (p.eval (GMP.encode G)).1))
    (h : Endpoints.Valid n m a) (run : p.Safe (n,a) z)
    (all : (Endpoints.graph h).Feasible Finset.univ) (i : ℕ) (hi : i < 4*m) :
    ∃ (b : Array ℕ) (u : Log (Array Bool)), Endpoints.Valid n m b ∧
      (∀ j, j ≠ i → a[j]? = b[j]?) ∧ p.Safe (n,b) u ∧ z.1 ≠ u.1 := by
  obtain ⟨b,good,same,neq⟩ := necessary (fun x => (p.eval x).1) win _ all i hi
  obtain ⟨u,other,_⟩ := p.safe_unique (n,b)
  rw [Endpoints.roundtrip h] at same neq
  exact ⟨b,u,good,same,other,by rw [(Code.safe_result run).1,(Code.safe_result other).1]; exact neq⟩

theorem solve (h : Screen.Guaranteed) : Statement := by
  obtain ⟨p,C,pos,spec⟩ := h
  obtain ⟨r,t,A,old,clean,same⟩ := normalized p
  let q := source r t
  have nn : 0 ≤ rate A C := by unfold rate; positivity
  refine ⟨Bounded.syntax_checked _,q.explicit,Constants.guarded_body q clean,q.explicit_noFill,
    fun x => ⟨(q.explicit_spec x).1,q.explicit.safe_unique x⟩,3*rate A C/2,by positivity,?_⟩
  intro n m a valid
  obtain ⟨z,run,unique⟩ := q.explicit.safe_unique (n,a)
  have original := spec n m (Endpoints.graph valid)
  rw [Endpoints.roundtrip valid] at original
  obtain ⟨v,⟨eq,len,win,price,probe⟩,_⟩ := original
  have value : z.1 = v.1 := (result run).trans
    ((same (n,a)).1.trans (congrArg Prod.fst eq))
  have cost := (same (n,a)).2
  have prior := prior_length p valid
  rw [eq] at prior
  simp only [eq,valid.1,Nat.mul_div_cancel_left m (by decide : 0 < 4)] at cost
  have limit := charge (allowance_one n m) price prior cost (q.explicit_spec (n,a)).2.2
  obtain ⟨bill,extras⟩ := q.explicit.safe_charge run (allowance_one n m) nn limit
  obtain ⟨events,loads⟩ := paid old t valid.1 run
  refine ⟨z,⟨run,by rw [value]; exact len,?_,bill,extras,events,
    (contains_pass a m).1.trans events,loads,?_,?_⟩,fun _ hz => unique _ hz.run⟩
  · rw [value]
    simpa only [Instance.Maximum,Instance.Feasible,Instance.forest_iff_no_cycle] using win
  · intro y good
    rw [probe _ good,value]
  apply forcing _ valid run
  intro G
  obtain ⟨w,⟨he,_,best,_⟩,_⟩ := spec n m G
  have ok : (q.explicit.eval (GMP.encode G)).1 = w.1 :=
    (q.explicit_spec _).2.1.trans ((same _).1.trans (congrArg Prod.fst he))
  rw [ok]
  exact best

end GMP.Execution.Strict
