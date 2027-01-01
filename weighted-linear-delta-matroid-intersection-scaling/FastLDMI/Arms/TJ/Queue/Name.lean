import FastLDMI.Arms.TJ.Queue.Usable

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

variable {F : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

def Names (π : A → V) (J : V → Board I K) (H : I → I → K)
    (z : I → Finset V) (W : List (Label (Idx A I) K)) (F : TF.Book V K W.length)
    (pick : Fin W.length → V) :=
  ∀ i, ∃ S n, Replay (symbols (feed π J H)) (W.get i).2.stack ∅ 0 S n ∧
    F.pick i = TF.decode (extra A z) S (W.get i).1.2 ∧
    ∃ a, src a ∈ S ∧ pick i = π a

theorem Table.names (p : Table h B s l C v z L J T π H W F)
    (d : Axis V) : ∃ pick, Names π J H z W F pick := by
  have all (i : Fin W.length) : ∃ a, ∃ S n,
      Replay (symbols (feed π J H)) (W.get i).2.stack ∅ 0 S n ∧
      F.pick i = TF.decode (extra A z) S (W.get i).1.2 ∧ src a ∈ S := by
    obtain ⟨r,y⟩ := p.usable d i
    obtain ⟨S,n,q,g⟩ := p.sheet.pick i
    obtain ⟨a,j,k,-⟩ := p.wins d y q
    exact ⟨_,_,_,q,g,show src a ∈ S by rw [k];simp⟩
  choose a x using all
  refine ⟨fun i => π (a i),fun i => ?_⟩
  obtain ⟨S,n,q,g,b⟩ := x i
  exact ⟨_,_,q,g,a i,b,rfl⟩

theorem Table.victory (p : Table h B s l C v z L J T π H W F)
    (d : Axis V) (y : Names π J H z W F pick) (q : F.starts r e) :
    Wins h B s l C r (pick e) (F.pick e) := by
  obtain ⟨S,n,w,m,a,t,u⟩ := y e
  obtain ⟨b,i,x,k,g,_⟩ := p.wins d q w
  have h := src_bundle.mp (x ▸ t)
  subst a
  rw [m,u,k,x,extra_decode]
  exact g

theorem Table.rule (p : Table h B s l C v z L J T π H W F)
    (d : Axis V) (m : V → V) (y : Names π J H z W F pick) :
    Many.Rule h B s ∅ m l C F pick := by
  refine ⟨by simp [erased,p.dim d],p.inside,by simp [erased,blank],
    fun r _ => p.miss d r,?_,?_,fun _ _ _ g => (p.victory d y g).first,
    fun _ _ _ g => (p.victory d y g).best⟩
  · intro i
    obtain ⟨r,g⟩ := p.usable d i
    exact ⟨r,by simp [erased,blank],g⟩
  intro i
  obtain ⟨r,g⟩ := p.usable d i
  exact ⟨(p.victory d y g).packet,(p.victory d y g).source⟩

end Queue

end
end FastLDMI.Arms.TJ
