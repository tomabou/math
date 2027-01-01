import WLMI.ThreadBits.PanelAtoms

/-! # Executed factors of the pending panel -/
noncomputable section
namespace WLMI.ThreadBits.Panels
open WLMI.History WLMI.Height WLMI.Panel WLMI.Gauss WLMI.Model
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.Twin (tree Value Link)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b m s t : ℕ} {x : V} {B : Pack K n d k}
    {f : X → Pack K n d k} {u : X → Fin n} {v : X → Fin (n+n)}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

abbrev pack (C : Machine K) (n d k : ℕ) :=
  codomainOf (Twin.Proofs.WLMI.Panel.emptyCode C.link (n:=n) (d:=d) (k:=k))

abbrev step (C : Machine K) (n d k : ℕ) :=
  domainOf (Twin.Proofs.WLMI.Panel.valueCode C.link (n:=n) (d:=d) (k:=k))

theorem runU (h : Joint C.g (Values B) b) (i : Fin n)
    {p : Build K f s} {a : Build K u t}
    (hp : Runs C b (tree p.program) x ((pack C n d k).repr B))
    (ha : Runs C b (tree a.program) x (.nat i.val)) :
    Runs C b (tree (Panel.UC p a).program) x ((Pending.vec C k).repr (Panel.U B i)) := by
  have hx : Runs C b (tree p.proj₂.proj₂.proj₂.proj₁.program) x (C.matrix B.2.P) := by
    exact (((hp.seq (Runs.plain rfl (C.out_snd _))).seq (Runs.plain rfl (C.out_snd _))).seq
      (Runs.plain rfl (C.out_snd _))).seq (Runs.plain rfl (C.out_fst _))
  have hy := (hp.pair ha).seq (Runs.plain rfl (C.repr (p:=Panel.leftCode)
    (Twin.Proofs.WLMI.Panel.leftCode C.link) (B,i)))
  exact (hx.pair hy).seq ⟨dots rfl (P h), C.repr (p:=Panel.dotsCode)
    (Twin.Proofs.WLMI.Panel.dotsCode C.link) (B.2.P,Panel.left B i)⟩

theorem runV (h : Joint C.g (Values B) b) (e : Fin (n+n))
    {p : Build K f s} {a : Build K v t}
    (hp : Runs C b (tree p.program) x ((pack C n d k).repr B))
    (ha : Runs C b (tree a.program) x (.nat e.val)) :
    Runs C b (tree (Panel.VC p a).program) x ((Pending.vec C k).repr (Panel.V B e)) := by
  have hx : Runs C b (tree p.proj₂.proj₂.proj₂.proj₂.program) x (C.matrix B.2.Q) := by
    exact (((hp.seq (Runs.plain rfl (C.out_snd _))).seq (Runs.plain rfl (C.out_snd _))).seq
      (Runs.plain rfl (C.out_snd _))).seq (Runs.plain rfl (C.out_snd _))
  have hy := (hp.pair ha).seq (Runs.plain rfl (C.repr (p:=Panel.rightCode)
    (Twin.Proofs.WLMI.Panel.rightCode C.link) (B,e)))
  exact (hx.pair hy).seq ⟨dots rfl (Q h), C.repr (p:=Panel.dotsCode)
    (Twin.Proofs.WLMI.Panel.dotsCode C.link) (B.2.Q,Panel.right B e)⟩

end WLMI.ThreadBits.Panels
end
