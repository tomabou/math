import Rank2.Internal.SpinLift

/-! On each sample, check the first and second moving copies of the
old prime bag. If a copy fails an internal test its certificate is a
full witness. Otherwise the original graph on the bag is retained. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut Polynomial Surface
open Rank2.Prime (Edge)

variable {m d n h w j : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {r : Directory m} {u v : K}
    {c : Fin samples → K} {τ : Fin n → Fin m} {M : Surface m K}
    {P : ℕ[X]} {q : Pool d m}

def audit (hd : 6 ≤ d) (q : Pool d m) : Inspect (Desk d m) m :=
  chain (.seq .fst (search hd m)) (invoke q)

def auditW (m w : ℕ) := searchW m + (1 + invokeW m w)
def auditH (P : ℕ[X]) (m h d : ℕ) := max (searchH h) (subH P m h d)

theorem audit_ok (hd : 6 ≤ d) (hq : Library q w P)
    (hp : Docket.Valid g h .arg (Docket.data z M.lhs M.mid M.rhs) z M.lhs M.mid M.rhs)
    (hh : 2 ≤ h) (ha : ActiveAt M) (hr : Lists r τ)
    (ht : Ready M → Naji.Prime (Edge (view (W M) τ))) :
    Checks g (audit hd q) (desk z M.lhs M.mid M.rhs r) M.lhs M.mid M.rhs
      (Ready M ∧ Quiet (W M) τ) (auditW m w) (auditH P m h d) := by
  have hs := (search_ok hp hd).pull
    (Peek.fst (A := Docket d m) (B := ListW m) g (Docket.data z M.lhs M.mid M.rhs) r)
  apply hs.next
  intro hl
  have he : Ready M := ⟨hl,ha⟩
  have hi : Setup g h z M.lhs M.mid M.rhs := ⟨hp.low,hh,hp.inj,hl,ha⟩
  exact (invoke_ok hi hr (ht he) hq).imp (fun h => ⟨he,h⟩)

def original (d m : ℕ) : Code (Buffer d m) (ListW m) := .seq (.seq .fst .fst) .snd

def partialTest (hd : 6 ≤ d) (o : Fin m) (q : Pool d m) (e : Fin samples) (B : Bool) :
    Inspect (Buffer d m) m :=
  testAt .arg (original d m) o e B (audit hd q)

def partialW (m w : ℕ) (B : Bool) := testW m (auditW m w) B
def partialH (P : ℕ[X]) (m h d : ℕ) (B : Bool) :=
  testH h (auditH P m (raisedH h B) d) B

theorem partial_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (hc : Batch g h (initial a C b) s u v c) (hr : Lists r τ)
    (hd : 6 ≤ d) (o : Fin m) (hq : Library q w P) (e : Fin samples) (B : Bool)
    (ht : let M := turn (initial a C b) s u v (c e) B
          Ready M → Naji.Prime (Edge (view (W M) τ))) :
    let M := turn (initial a C b) s u v (c e) B
    Checks g (partialTest hd o q e B) (basis z a C b s r u v,c) a C b
      (Ready M ∧ Quiet (W M) τ) (partialW m w B) (partialH P m h d B) := by
  have hp := Peek.fst (A := Basis d m) (B := Point samples) g (basis z a C b s r u v) c
  have hl := hp.left.right.cost (low_list g r)
  exact test_ok hi hv hc (Peek.arg ..) hl o e B (fun hs =>
    audit_ok hd hq hs (hi.bound.trans (le_raised ..)) ((hc.good e).active (ready hi) B) hr ht)

def checkPair (hd : 6 ≤ d) (o : Fin m) (q : Pool d m) (e : Fin samples) :
    Inspect (Buffer d m) m :=
  chain (partialTest hd o q e false) (partialTest hd o q e true)

def pairW (m w : ℕ) := partialW m w false + (1 + partialW m w true)
def pairH (P : ℕ[X]) (m h d : ℕ) := max (partialH P m h d false) (partialH P m h d true)

theorem pair_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (hc : Batch g h (initial a C b) s u v c) (hr : Lists r τ) (he : Seed a C b s τ)
    (hd : 6 ≤ d) (o : Fin m) (hq : Library q w P) (e : Fin samples) :
    Checks g (checkPair hd o q e) (basis z a C b s r u v,c) a C b
      (Saved (initial a C b) s u v (c e) τ) (pairW m w) (pairH P m h d) := by
  have h₁ := partial_ok hi hv hc hr hd o hq e false
    (fun hy => (hc.good e).first_prime (ready hi) hy he.path he.rigid)
  apply h₁.next
  rintro ⟨hy,hq'⟩
  have h₂ := partial_ok hi hv hc hr hd o hq e true
    (fun hz => (hc.good e).second_prime (ready hi) hy hz he.path he.rigid hq')
  exact h₂.imp (fun h => (hc.good e).saved (ready hi) hy h.1 he.path he.rigid hq' h.2)

variable {A : Wire} {x : A K} {F : Fin samples → Inspect A m} {R : Fin samples → Prop}

def sweep (F : Fin samples → Inspect A m) : List (Fin samples) → Inspect A m
  | [] => noWitness m
  | i::l => chain (F i) (sweep F l)

def sweepW (m w k : ℕ) := k*(w+1) + (1+m*3)

theorem sweep_ok (hf : ∀ i, Checks g (F i) x a C b (R i) w j) (l : List (Fin samples)) :
    Checks g (sweep F l) x a C b (∀ i ∈ l, R i) (sweepW m w l.length) (max 2 j) := by
  induction l with
  | nil =>
    exact (Checks.pass g _ (by simp : ∀ i ∈ ([] : List (Fin samples)), R i)).weaken
      (by simp [sweepW]) (le_max_left ..)
  | cons i l ih =>
    refine ((hf i).next (fun hi => ih.imp (fun h k hk => ?_))).weaken ?_ ?_
    · rcases List.mem_cons.mp hk with rfl|hk
      · exact hi
      · exact h k hk
    · rw [List.length_cons,sweepW,sweepW,Nat.succ_mul]; omega
    · omega

def everySample (F : Fin samples → Inspect A m) := sweep F (List.finRange samples)
def everyW (m w : ℕ) := sweepW m w samples

theorem every_ok (hf : ∀ i, Checks g (F i) x a C b (R i) w j) :
    Checks g (everySample F) x a C b (∀ i, R i) (everyW m w) (max 2 j) := by
  have he := sweep_ok hf (List.finRange samples)
  rw [List.length_finRange] at he
  exact he.imp (fun h i => h i (by simp))

end Rank2.Internal.Sack.Spin
