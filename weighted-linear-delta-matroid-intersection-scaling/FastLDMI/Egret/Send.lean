import FastLDMI.Egret.Launch

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Egret
open Global.Finder Arms Polar Reef Crag Ibis
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}
variable {D : List U} {v : Pool k Z A} {o : List.Forall₂ (Match n) Z Y}
open Pulse
variable {C : Context U V K} {send : Send U K} {fast : Fast L send n}
    {J₀ : List U} {X : Site V K} {c₀ d₀ b₀ n₀ : ℕ} {j₀ : Carries C X L T c₀ d₀ b₀ n₀}


include g₀ τ j₀ in
theorem dispatch_ok (d : Fen.Frame C.dummy C.embed C.project) :
    Fast L (dispatch C T J 0) (10+62*J.length+c₀*b₀) := by
  intro x
  have m (i : U) (n : i ∈ J) : restrictTo J x i = x i := if_pos n
  have h := Rules.cash (g₀:=g₀) (τ:=τ) m
  obtain ⟨⟨a,b⟩,y⟩ := j₀.quick (restrictTo J x)
  constructor
  · simp only [dispatch,bind_val,ref_val,load_val d]
    exact ⟨a.trans (List.map_congr_left fun _ v => Rules.same (g₀:=g₀) (τ:=τ) v m),
      fun _ u => (b _ u).trans (congrFun h _)⟩
  simp only [dispatch,bind_time,ref_time,load_val d]
  have := load_time C.embed J x 0
  have := reset_time C.embed J (C.lift (restrictTo J x))
  omega

/-- Test one unit column. This is only used during preprocessing. -/
def probe (w₀ : Axis U) (send : Send U K) (i : U) := do
  let x ← tab w₀ fun j => do
    let b ← equal w₀ i j
    test b (fun _ => ref (1:K)) (fun _ => ref 0)
  let z ← send x
  Pulse.fst z

include fast in
theorem probe_ok (w₀ : Axis U) (i : U) :
    (probe w₀ send i).Ensures (· = (special L.entries).map (fun e => e.vec i))
      (8+w₀.len*11+n) := by
  let p (j : U) := do
    let b ← equal w₀ i j
    test b (fun _ => ref (1:K)) (fun _ => ref 0)
  have e : (tab w₀ p).val = Star.unitVec K i := by
    funext j;simp [tab_val,p,equal,test_val,Star.delta]
  have t := tab_le w₀ (p:=p) (n:=7) (by intro j;simp [p,equal,test_time])
  obtain ⟨⟨z,_⟩,t'⟩ := fast (Star.unitVec K i)
  change Ensures (tab w₀ p >>= fun x => send x >>= Pulse.fst) _ _
  simp only [Ensures,bind_time,bind_val,Pulse.fst,e,z]
  exact ⟨List.map_congr_left (fun _ _ => Star.unit_dot _ _),by omega⟩

end
end FastLDMI.Egret
