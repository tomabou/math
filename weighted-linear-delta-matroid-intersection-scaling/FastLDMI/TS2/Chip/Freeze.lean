import FastLDMI.TS2.Chip.Layout

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress
open Pulse (fill fill_val fill_time cell cell_val cell_time read ref put roll tab
  bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n m l k : ℕ} {L M : List V} {w : V → ℕ} {x y h : V}
    {B : Matrix V V K} {s : Slots V} {f : V → K}
    {d : Axis V} {e : Fin m → V} {R : Finset V}
    {P : Front.Picks V K (m+2)}

variable [Fintype V]

variable {a : Fin n → V} {z : Layout V K n} {β : Matrix V V K}
    {α : MM.Seed} {δ : MM.Bank} {c C N : ℕ}
open Pulse (vector vector_val vector_time)

def retained (H : Fin l → Front.Node V K k) :=
  tab (Strip.fin l) fun i => do
    let p ← read H i
    Pulse.fst p

theorem retained_time (H : Fin l → Front.Node V K k) :
    (retained H).time ≤ 4+l*10 := by
  refine (tab_le _ (n:=6) (fun _ => le_rfl)).trans ?_
  rw [Strip.fin_len]

def freeze (e : Fin m → V) (L : List V) (P : Front.Picks V K (m+2))
    (t : Fin n → Fin P.length → K) := do
  let H ← vector P
  let r ← retained H
  let b ← vector L
  let _ ← ref m
  let _ ← ref L.length
  let _ ← ref P.length
  let _ ← ref e
  let _ ← ref b
  let _ ← ref r
  let _ ← ref t
  ref (Layout.mk m L.length P.length e b r t)

theorem freeze_val (e : Fin m → V) (L : List V) (P : Front.Picks V K (m+2))
    (t : Fin n → Fin P.length → K) :
    (freeze e L P t).val = ⟨m,L.length,P.length,e,L.get,Front.code P,t⟩ := by
  simp only [freeze,bind_val,ref_val,vector_val]
  rfl

theorem freeze_time (e : Fin m → V) (L : List V) (P : Front.Picks V K (m+2))
    (t : Fin n → Fin P.length → K) :
    (freeze e L P t).time ≤ 30+17*P.length+7*L.length := by
  have h := retained_time P.get
  simp only [freeze,bind_time,vector_time,vector_val,ref_time]
  omega

theorem stamp (u : s.Total B f) (p : s.hub h = h) (v : Dense s h e)
    (g : Good s h e B f w x P) (a : Fin n → V)
    {t : Fin n → Fin P.length → K}
    (r : ∀ i j, t i j = Front.coeff P (signature s h e B f x) (a i) (Front.code P j)) :
    Fits s h B f w a (freeze e (major e P) P t).val
      (Front.keys P) (Front.coeff P (signature s h e B f x)) := by
  obtain ⟨x,y,_⟩ := major_ok v g
  rw [freeze_val]
  refine ⟨g.frame u p v,v,fun _ _ z => x.get_inj_iff.mp z,?_,
    Front.Choice.inj g,Front.code_range _,Front.Choice.bound g,r⟩
  change univ.image (major e P).get = _
  rw [←y]
  ext i
  simp [List.mem_iff_get]

end Chip

end
end FastLDMI.TS2
