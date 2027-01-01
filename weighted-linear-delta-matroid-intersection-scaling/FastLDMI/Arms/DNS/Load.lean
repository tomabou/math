import FastLDMI.Arms.DNS.Operations
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Component slots and the search potential -/

structure Slot (V : Type) where
  pin : Pin V
  onPath : Bool

abbrev Status (V : Type) := Option (Slot V)

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}


def paint (b : Bool) : Option (Pin V) → Status V
  | none => none
  | some p => some ⟨p,b⟩

def weight (G : Gauge V) : Status V → ℕ
  | none => 0
  | some x => G.cap+1+x.pin.need.length+(if x.onPath then 0 else 1)

def liveFee (G : Gauge V) : Status V → ℕ
  | none => 0
  | some _ => G.cost+200

def price (G : Gauge V) (x : Status V) := 300*weight G x + liveFee G x

def Sound (h : V → V) (B : Matrix V V K) (G : Gauge V) (l : List V) : Status V → Prop
  | none => G.closed l
  | some x => Block h B G l x.pin

def onPath : Status V → Bool
  | none => false
  | some x => x.onPath

def small (G : Gauge V) (v : Status V) := weight G v ≤ 2*G.cap+2

def stashed (G : Gauge V) (v : Status V) := price G v ≤ 300*(2*G.cap+2)+(G.cost+200)

omit [DecidableEq V] in
theorem Attached.seed {v : Option (Pin V)} (a : Attached h B G [i] v) :
    Sound h B G [i] (paint false v) ∧ small G (paint false v) ∧
    stashed G (paint false v) ∧ onPath (paint false v) = false := by
  cases v with
  | none => exact ⟨a,Nat.zero_le _,Nat.zero_le _,rfl⟩
  | some P =>
    change Block h B G [i] P at a
    have w := a.width
    simp only [List.length_cons,List.length_nil] at w
    refine ⟨a,?_,?_,rfl⟩
    · simp only [small,paint,weight,Bool.false_eq_true,if_false];omega
    simp only [stashed,price,paint,liveFee,weight,Bool.false_eq_true,if_false];omega

omit [DecidableEq V] in
theorem Sound.together {v : Status V} (a : Sound h B G l v) : G.together l := by
  cases v with
  | none => exact Gauge.closed.together a
  | some x => exact Block.together a

def attach (P Q : Pin V) : Option (Pin V) → Measured (Status V)
  | none => ⟨none,steps [.read,.jump,.write]⟩
  | some R =>
    let a := paste Q.need P.need
    let b := paste a.result R.need
    ⟨some ⟨⟨R.role,b.result⟩,true⟩,a.time+b.time+steps [.read,.jump,.read,.read,.read,.jump,
       .read,.read,.jump,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩

structure Fewer (G : Gauge V) (P Q : Pin V) (v : Status V) : Prop where
  fuel : weight G v + 1 ≤ weight G (some ⟨P,true⟩) + weight G (some ⟨Q,true⟩)
  fees : price G v + G.cost + 500 ≤ price G (some ⟨P,true⟩) + price G (some ⟨Q,true⟩)
  walk : v = none ∨ onPath v = true

omit [DecidableEq V] in
theorem Matched.attach {v : Option (Pin V)} (g : Matched B G (l ++ r) P.role Q.role v)
    (a : Block h B G l P) (b : Block h B G r Q) (u : G.coupled l r) :
    Sound h B G (l ++ r) (DNS.attach P Q v).result ∧
    Fewer G P Q (DNS.attach P Q v).result ∧
    (DNS.attach P Q v).time ≤ 26+20*G.cap*l.length := by
  cases v with
  | none =>
    refine ⟨g,⟨?_,?_,Or.inl rfl⟩,?_⟩
    · simp [DNS.attach,weight];omega
    · simp [DNS.attach,price,liveFee,weight];omega
    simp [DNS.attach,steps];omega
  | some R =>
    change Bridge B G (l ++ r) P.role Q.role R at g
    have w := a.width
    have z := g.width
    simp only [DNS.attach,paste_result]
    refine ⟨a.bundle b u g,⟨?_,?_,Or.inr rfl⟩,?_⟩
    · simp only [weight,if_true,List.length_append];omega
    · simp only [price,liveFee,weight,if_true,List.length_append];omega
    simp only [paste_time,steps,List.length_cons,List.length_nil]
    rw [show 20*G.cap*l.length = 10*(2*G.cap*l.length) by ring]
    omega

def Operations.combine (D : Operations V) (T : Seg V) (P Q : Pin V) :
    Measured (Seg V × Status V) :=
  let z := D.bring T P.role Q.role
  let a := attach P Q z.result.2
  ⟨(z.result.1,a.result),z.time+a.time+steps [.read,.read,.jump,.read,.read,.jump,.read,.write,.write]⟩

theorem Supplies.combine (g : Supplies h B G xs k D) (e : Index B xs k G.space T)
    (a : Block h B G l P) (b : Block h B G r Q) (u : G.coupled l r)
    (m : ∀ x ∈ l ++ r, x ∈ G.space) :
    let z := D.combine T P Q
    Index B xs k G.space z.result.1 ∧ Sound h B G (l ++ r) z.result.2 ∧
    Fewer G P Q z.result.2 ∧ z.time+reserve xs k z.result.1 ≤
      reserve xs k T + G.cost + 45+20*G.cap*l.length := by
  obtain ⟨w,y⟩ := g.bring e a.allowed b.allowed m (a.together.join b.together u)
  obtain ⟨v,f,o⟩ := y.attach a b u
  have t := w.time
  refine ⟨w.index,v,f,?_⟩
  simp only [Operations.combine,steps,List.length_cons,List.length_nil]
  omega

end FastLDMI.Arms.DNS
