import Rank2.Internal.PermitRun

/-! Repeated paid tree searches, sharing both the bank and the data
needed for the exclusion test. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys.Tree.Permit
open Matrix Run Code Polynomial Internal Local Finset Large Large.Flow
variable {n w h b : ℕ} {K I J : Type} [Field K] {g : Gauge K} [DecidableEq I]
  {t t₁ t₂ : Tree I} {e : I} {X : Matrix (Fin n) I K} {E : Finset I}
  [DecidableEq K] {u₀ : t.Bank n K} {i j : Fin n} {c : K}
  {A : Wire} {a : A K} {p : Code A (t.Input n)} {q : I → Code A Flag}

def once (t : Tree I) (q : I → Code A Flag) (i j : Fin n) (v : Code A Scalar)
    (r : Code A (t.Bank n)) : Flow A A (Option I) :=
  (probe i j (fun e => .seq .fst (q e)) t .snd).runOn (.pair .arg (.pair v r))

def batch (t : Tree I) (q : I → Code A Flag) (x y : J → Fin n) (v : J → Code A Scalar)
    (r : Code A (t.Bank n)) : List J → Flow A A (Option I)
  | [] => ret none
  | k::ks => (once t q (x k) (y k) (v k) r).bind fun
    | some e => ret (some e)
    | none => batch t q x y v r ks

def rate (t : Tree I) (E : Finset I) (w b : ℕ) :=
  w + (260*(t.depth+1)+(b+1))*(E.card+1)

variable {v₀ : Code A Scalar} {r : Code A (t.Bank n)}
theorem once_ok (ht : t.Proper) (hs : Sound g h X t u₀) (i j : Fin n)
    (hv : Cost g v₀ a c w h) (hr : Cost g r a u₀ 0 h)
    (hq : ∀ e, Large.Tests (q e) (height g) a (e ∈ E) b (checkH h)) :
    ∃ o, Found X t.keys E i j c o ∧
      Holds (once t q i j v₀ r) (height g) a a o (rate t E w b) (checkH h) := by
  let W := Both A (t.Input n)
  let u : W K := (a,c,u₀)
  have he : ∀ e, Large.Tests (.seq .fst (q e)) (height g) u (e ∈ E) b (checkH h) := by
    intro e
    obtain ⟨f,hf,hm⟩ := hq e
    have hx : Meets ((.fst : Code W A).run (height g) u) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    exact ⟨f,hf,(seq_meets hx hm).weaken (by omega) (by omega)⟩
  have hw : Cost g (.snd : Code W (t.Input n)) u (c,u₀) 0 h :=
    Cost.snd (A:=A) (B:=t.Input n) a ⟨hv.low,hr.low⟩
  obtain ⟨o,ho,hm⟩ := probe_ok ht hs hw i j he
  have hx : Meets ((.arg : Code A A).run (height g) a) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨o,ho,(hm.runOn (pair_meets hx (hv.pair hr).run)).weaken
    (by unfold rate;have := work_le b E t o;omega) (by unfold checkH;omega)⟩

variable {z : J → K} {v : J → Code A Scalar}

theorem batch_ok (ht : t.Proper) (hs : Sound g h X t u₀) (x y : J → Fin n)
    (hv : ∀ j, Cost g (v j) a (z j) w h) (hr : Cost g r a u₀ 0 h)
    (hq : ∀ e, Large.Tests (q e) (height g) a (e ∈ E) b (checkH h)) (L : List J) :
    ∃ o, Result X t.keys E x y z L o ∧
      Holds (batch t q x y v r L) (height g) a a o (L.length*rate t E w b) (checkH h) := by
  induction L with
  | nil =>
    exact ⟨none,fun _ _ _ _ hi => (List.not_mem_nil hi).elim,
      (ret_spec _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
  | cons k L ih =>
    obtain ⟨o,ho,hp⟩ := once_ok ht hs (x k) (y k) (hv k) hr hq
    let f : Option I → Flow A A (Option I) := fun
      | some e => ret (some e)
      | none => batch t q x y v r L
    rw [batch,List.length_cons,Nat.succ_mul]
    cases o with
    | some i =>
      exact ⟨some i,⟨ho.1,ho.2.1,k,List.mem_cons_self,ho.2.2⟩,
        (hp.bind (f:=f) (ret_spec _ _ _)).weaken (by omega) (by omega)⟩
    | none =>
      obtain ⟨o,ho',hp'⟩ := ih
      refine ⟨o,?_,(hp.bind (f:=f) hp').weaken (by omega) (by omega)⟩
      cases o with
      | some i =>
        obtain ⟨a₁,a₂,j,hj,hj'⟩ := ho'
        exact ⟨a₁,a₂,j,List.mem_cons_of_mem _ hj,hj'⟩
      | none =>
        intro e he hn j hj
        rcases List.mem_cons.mp hj with rfl | h
        · exact ho e (mem_sdiff.mpr ⟨he,hn⟩)
        exact ho' e he hn _ h

end Rank2.Keys.Tree.Permit
