import NR15.Run.Network

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

variable {d : Mem S} {f : X → Bool}
theorem source.at_batch (u : source B l pad xs) (h : 0 < B) (e : l[i]? = some arr)
    (m : i*B < xs.length) : arr 0 = xs[i*B] := by
  have t := u _ m
  simpa [Stream,Nat.mul_div_cancel _ h,e] using t

/-- We observe the first token of each output batch. A terminal state
only needs to repeat its answer to the next multiple of B. -/
def Finish (f : X → Bool) (B m : ℕ) (xs : List X) (z : X) :=
  m*B < xs.length ∧ xs.length ≤ (m+1)*B ∧
  (∀ i < m, ∀ t, xs[i*B]? = some t → f t = true) ∧ xs[m*B]? = some z ∧ f z = false

theorem Network.ship (g : Network r K ρ B d n xs) (b : 0 < B) (k : 0 ≤ K)
    (v : Finish f B m xs z) (q : f x = true) (e : m+1 ≤ j)
    (price : ((m:ℝ)+1)*(n*K+reserve B ρ) + n*reserve B ρ + 1 ≤ t) :
    ∃ arr : Mem X,
      Delivers check (move r) (Tag f) (((fresh d B (fun _ => x),fun _ => x),n),j) arr t ∧
      arr 0 = z := by
  obtain ⟨h,lw,qw,w,wz⟩ := v
  have u : 0 < n := by
    by_contra! l
    rw [g.start (by omega),List.length_nil] at h
    omega
  obtain ⟨L,_,l,v,r₀⟩ := g.transmit lw (fun _ => x)
  have e₀ := l u
  let a := L[m]'(by omega)
  have t₀ : L[m]? = some a := List.getElem?_eq_getElem (by omega)
  have y : a 0 = z := (v.at_batch b t₀ h).trans
    (Option.some.inj ((List.getElem?_eq_getElem h).symm.trans w))
  have m₀ : ∀ i < m, ∀ b, L[i]? = some b → f (b 0) = true := by
    intro i p r e
    have d := lt_of_le_of_lt (Nat.mul_le_mul_right B p.le) h
    rw [v.at_batch b e d]
    exact qw i p _ (List.getElem?_eq_getElem d)
  have p := r₀ L.length le_rfl
  rw [List.take_length] at p
  refine ⟨a,⟨L,K,reserve B ρ,k,p,tag_make q e₀ m₀ t₀ (y.symm ▸ wz),e₀.trans_le e,?_⟩,y⟩
  change (L.length:ℝ)*(n*K+reserve B ρ) + n*reserve B ρ + 1 ≤ t
  rw [e₀,Nat.cast_add,Nat.cast_one]
  exact price

abbrev Input (S X : Type) := (ℕ × ℕ × ℕ) × Mem S × X

def start (u : Input S X) : Driver (Seat S X) (Mem X) × ℕ :=
  (((fresh u.2.1 u.1.1 (fun _ => u.2.2),fun _ => u.2.2),u.1.2.1),u.1.2.2)

theorem change {u v : Mem (Seat S X)}
    (e : ∀ i < n, u i = v i)
    (p : Plan check (move r) K A u n l) : Plan check (move r) K A v n l := by
  induction p with
  | zero => exact .zero
  | @step n _ _ _ _ w t ih =>
    rw [e n (Nat.lt_succ_self _)] at w
    exact .step (ih fun i h => e i (Nat.lt_succ_of_lt h)) w t

def launch (u : Input S X) : Driver (Seat S X) (Mem X) × ℕ :=
  let v := start u
  (((tab (v.1.1.1 0) u.1.2.1 v.1.1.1,v.1.1.2),v.1.2),v.2)

theorem paid_launch {a : I → Input S X} {T : I → ℝ}
    (o : Budget T) (bound : ∀ i, ((a i).1.2.1:ℝ) ≤ T i) :
    Paid F a (fun i => launch (a i)) T := by
  have t := Fixed.var (F:=F) (X:=Input S X)
  have h := t.fst.snd.fst
  have y : Fixed F (fun x : Input S X => (start x).1.1.1 0) := by simp only [start,fresh];circuit
  have z : Fixed F (fun e : Input S X × ℕ => (start e.1).1.1.1 e.2) := by simp only [start,fresh];circuit
  exact (((h.payTab y z a o bound).pair (t.snd.snd.empty.paid a o)).pair
    (h.paid a o)).pair (t.fst.snd.snd.paid a o)

end Flow

end NR15.Run
