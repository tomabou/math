import Tests.LongRun
import Tests.GuardCosts

/-!
# The grouped stars under the strict scalar semantics

Normalize the very continuation used in LongRun.tight. The extra
initialization and the replacement of the first scan can only increase
the source count. Guard insertion can shorten some accesses, so the
reverse comparison uses one positive integer fixed by the code.
The resulting lower bound concerns this one implementation.
-/

namespace GMP.Sharp

open GMP.Execution GMP.Execution.Strict GMP.LongRun

/-- Verify the full strict outcome while keeping the source and
continuation visible, so they can also be used for the lower bound. -/
private theorem outcome {p : GraphicCode} {C : ℝ} {r : Rest} {f : Tail} {A : ℕ}
    (ok : ∀ n m (G : Instance (Fin n) (Fin m)),
      ∃! z, (Screen.compile p).Executes (GMP.encode G) z ∧ Meets C G (erase z))
    (pos : 0 ≤ C) (old : Screen.step = Strict.dispatch Screen.labels r)
    (same : ∀ x, ((source r f).eval x).1 = ((Screen.compile p).eval x).1 ∧
      ((source r f).eval x).2.length =
        ((Screen.compile p).eval x).2.length + A + 4 + 6*(x.2.size/4))
    {n m : ℕ} {a : Array ℕ} (valid : Endpoints.Valid n m a)
    {z : Log (Array Bool)} (run : (source r f).explicit.Safe (n,a) z) :
    Outcome (source r f).explicit (3*Strict.rate A C/2) valid z := by
  let q := source r f
  have good := ok n m (Endpoints.graph valid)
  rw [Endpoints.roundtrip valid] at good
  obtain ⟨v,⟨trace,best⟩,_⟩ := good
  have eq := (Code.executes_iff ..).mp trace
  simp only [Meets,erase] at best
  have value := (Strict.result run).trans (same (n,a)).1
  have cost := (same (n,a)).2
  have prior := prior_length p valid
  rw [eq] at prior
  simp only [eq,valid.1,Nat.mul_div_cancel_left m (by decide : 0 < 4)] at cost
  have nn : 0 ≤ Strict.rate A C := by unfold Strict.rate; positivity
  have limit := Strict.charge (allowance_one n m) best.2.2 prior
    cost (q.explicit_spec (n,a)).2.2
  obtain ⟨bill,extra⟩ := q.explicit.safe_charge run (allowance_one n m) nn limit
  obtain ⟨events,loads⟩ := Strict.paid old f valid.1 run
  refine ⟨run,by rw [value,eq]; exact best.1,?_,bill,extra,events,
    (contains_pass a m).1.trans events,loads,?_,?_⟩
  · rw [value,eq]
    simpa only [Instance.Maximum,Instance.Feasible,Instance.forest_iff_no_cycle]
      using best.2.1
  · intro t hit
    rw [value,Screen.exact_run hit p]
  · intro all i hi
    have win (G : Instance (Fin n) (Fin m)) :
        G.Maximum (GMP.decode m ((Screen.compile p).eval (GMP.encode G)).1) := by
      obtain ⟨u,⟨tr,meet⟩,_⟩ := ok n m G
      rw [(Code.executes_iff ..).mp tr]
      simpa only [erase] using meet.2.1
    obtain ⟨b,valid',same',different⟩ := Locality.necessary
      (fun x => ((Screen.compile p).eval x).1) win _ all i hi
    rw [Endpoints.roundtrip valid] at same' different
    obtain ⟨u,other,_⟩ := q.explicit.safe_unique (n,b)
    exact ⟨b,u,valid',same',other,by
      rw [value,(Strict.result other).trans (same (n,b)).1]
      exact different⟩

/-- One guarded code with a uniform upper bound and a matching
lower bound on every grouped star. Both use the physical log in Safe.
The constants and program precede the entire input quantification. -/
theorem tight :
    Bounded.Library (ZMod 2) ∧
    ∃ (a : Panels.Shelf.Programs) (p : GraphicCode) (r : Rest) (f : Tail) (A : ℕ)
        (C : ℝ) (K : ℕ),
      let q := (source r f).explicit
      let solver := Capped.solver (Panels.Shelf.backend a FourStars.Calendar.installed.methods)
      GMP.Solves solver ∧ (∀ x, erase (p.base.eval x) = solver.run x) ∧
      0 ≤ C ∧ 0 < K ∧ Constants.literals q = [] ∧ q.noFill = true ∧
      (∀ x, q.Defined x ∧ ∃! z, q.Safe x z) ∧
      (∀ x z, q.Safe x z → z.1 = ((Screen.compile p).eval x).1 ∧
        let L := ((source r f).eval x).2.length
        L = ((Screen.compile p).eval x).2.length + A + 4 + 6*(x.2.size/4) ∧
        ((Screen.compile p).eval x).2.length ≤ L ∧
        L ≤ K*z.2.length ∧ 2*z.2.length ≤ 15*L) ∧
      (∀ n m (a : Array ℕ) (h : Endpoints.Valid n m a), ∃! z, Outcome q C h z) ∧
      ∀ (k : ℕ) (hk : 2 ≤ k), ∃! z, q.Safe (GMP.encode (family k)) z ∧
        z.1 = GMP.mask (finished k hk false) ∧
        9 * Time.target (vertices k) (labels k) ≤ (K : ℝ)*z.2.length ∧
        (z.2.length : ℝ) ≤ C * Time.target (vertices k) (labels k) := by
  obtain ⟨a,p,_,C,_,pos,solves,all,link,stars⟩ := LongRun.tight
  obtain ⟨r,f,A,old,clean,same⟩ := normalized p
  let t := source r f
  let q := t.explicit
  obtain ⟨K,positive,compare⟩ := GMP.Execution.Floor.stable t
  have preserve (x) (z) (run : q.Safe x z) :
      z.1 = ((Screen.compile p).eval x).1 ∧
      let L := ((source r f).eval x).2.length
      L = ((Screen.compile p).eval x).2.length + A + 4 + 6*(x.2.size/4) ∧
      ((Screen.compile p).eval x).2.length ≤ L ∧
      L ≤ K*z.2.length ∧ 2*z.2.length ≤ 15*L := by
    obtain ⟨u,⟨safe,out,lo,hi⟩,_⟩ := compare x
    obtain rfl := (q.safe_unique x).unique run safe
    refine ⟨out.trans (same x).1,(same x).2,?_,lo,hi⟩
    rw [(same x).2]
    omega
  refine ⟨Bounded.syntax_checked _,a,p,r,f,A,3*Strict.rate A C/2,K,solves,link,
    by unfold Strict.rate; positivity,positive,Constants.guarded_body t clean,t.explicit_noFill,
    fun x => ⟨(t.explicit_spec x).1,q.safe_unique x⟩,preserve,?_,?_⟩
  · intro n m a valid
    obtain ⟨z,run,unique⟩ := q.safe_unique (n,a)
    exact ⟨z,outcome all pos old same valid run,fun _ other => unique _ other.run⟩
  · intro k hk
    obtain ⟨z,run,unique⟩ := q.safe_unique (GMP.encode (family k))
    obtain ⟨_,step,lo,mid,_⟩ := stars k hk
    obtain ⟨value,_,paid,covered,_⟩ := preserve _ _ run
    have output := (Code.executes_iff ..).mp step.trace
    have upper := (outcome all pos old same (Endpoints.encode_valid (family k)) run).price
    rw [allowance_pos (LongRun.small hk).npos] at upper
    refine ⟨z,⟨run,value.trans (congrArg Prod.fst output),lo.trans ?_,upper⟩,
      fun _ other => unique _ other.1⟩
    exact_mod_cast mid.trans (paid.trans covered)

#print axioms tight

end GMP.Sharp
