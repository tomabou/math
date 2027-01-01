import FastLDMI.Falcon.Published

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Falcon
open Global.Finder Arms Polar Reef Crag Ibis Egret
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
open Pulse
variable {C : Context U V K} {X : Site V K}
    {β b₀ n₀ : ℕ} {D : Axis V} {j₀ : Carries C X L T c N b₀ n₀}
    {unpack : Finset V → Pulse (Finset U)}
variable {r₀ : Ready w₀ D C T S h L unpack pick β c N b₀}
    {t₀ : Labels k L.entries (k::A) tag} {align : (special L.entries).map tag = A}


include w g₀ t₀ j₀ align r₀

theorem finish_time (v : f p ≠ 0) :
    (finish w₀ D k p S f h q a C T unpack A (L.entries.map tag)).time ≤
      2000*β*w₀.len*Heavy.side S h := by
  have fast := awake (j₀:=j₀) (g₀:=g₀) (r₀:=r₀) (t₀:=t₀) (align:=align)
  have b := thin (j₀:=j₀) (g₀:=g₀) (r₀:=r₀) (t₀:=t₀) (align:=align)
  have m := narrow (j₀:=j₀) (g₀:=g₀) (r₀:=r₀) (t₀:=t₀) (align:=align)
  have z : T.rods.length ≤ Heavy.side S h := by
    rw [j₀.rods];exact Ibis.size (τ:=t₀) (g₀:=g₀) w v
  have x := tab_le D (p:=fun _ => ref (0:K)) (n:=1) (fun _ => le_rfl)
  have y := paint_time (fast:=fast) w₀ q k a A (k::A)
  have t := ranks_time w₀ (L.entries.map tag)
  have r := basket_time w₀ (L.entries.map tag) T.items
  have u := (Jet.issue_ok (s:=S) (h:=h) (q:=q) (a:=a) (l:=0) (D:=T.rods)).2
  have e := Rules.length (w:=w) (g₀:=g₀)
  rw [← w₀.length_eq] at e
  apply le_trans _ (Budget.setup (v:=r₀.room) b m z)
  simp only [finish,bind_time,ref_time,ref_val,Pulse.cons,show (tab D fun _ => ref (0:K)).val = 0 from rfl]
  rw [List.length_cons] at y
  rw [List.length_map] at t r
  omega

def Solution (k : U) (S : Slots U) (B : Matrix U U K) (f : U → K) (h : U)
    (q : U → ℤ) (a : ℤ) (γ : ℕ) (m : Heavy.Machine U K) :=
  ∃ u, Heavy.Issued k S B f h q a u m γ ∧ Heavy.Flow k S B f h q a u m

theorem finish_ok (v : f p ≠ 0) :
    (finish w₀ D k p S f h q a C T unpack A (L.entries.map tag)).Ensures
      (Solution k S B f h q a (fee β)) (2000*β*w₀.len*Heavy.side S h) := by
  obtain ⟨x,y⟩ := release (w:=w) (j₀:=j₀) (g₀:=g₀) (r₀:=r₀) (t₀:=t₀) (align:=align)
  refine ⟨issued (w:=w) (g₀:=g₀) (u:=y) (τ₀:=by rw [x];exact t₀) v,?_⟩
  exact finish_time (w:=w) (j₀:=j₀) (g₀:=g₀) (r₀:=r₀) (t₀:=t₀) (align:=align) v

end
end FastLDMI.Falcon
