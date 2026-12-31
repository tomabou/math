import Rank2.Forest.ExposureTest

/-! Both exits, including the full displaced point and three
finite addresses. A window witness is extended by summation at
repeated ambient coordinates before adding the incumbent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}

def Current (a : Left m K) (C : Mid m K) (b : Right m K) (u : Fin m → K) (M : Surface m K) :=
  ∃ R, Resolves C (scales u) R ∧ a*R*b = 0 ∧ M = Surface.point a C R b

def Solution (M : Surface m K) (x y r : Fin m) :=
  (∃ k, Whole (normal M) k) ∨ Roots (normal M) x y r

omit [DecidableEq K] in
theorem Current.witness (h : Current a C b u M) {v : Fin m → K}
    (hw : Witness M.lhs M.mid M.rhs v) : Witness a C b (u+v) := by
  obtain ⟨_,hr,he,rfl⟩ := h
  exact Short.step hr he hw

omit [DecidableEq K] in
theorem Current.done (h : Current a C b u M) (hg : Safe G M)
    (hl : Local M.lhs M.mid M.rhs (Support.all m)) (hs : Solution M x y r) :
    Exposure a C b (u,![x,y,r]) := by
  obtain ⟨R,hr,he,rfl⟩ := h
  exact .inr ⟨R,hr,he,hl,hg.active,Shield.atomic hg hl,Shield.linked hg hl,hs⟩

variable {A : Wire} {X : A K} {q : Code A (Point m)}

def reply (q : Code A (Point m)) (x y r : Fin m) : Code A (Emergence m) :=
  .pair q (.tab (fun i : Fin 3 => .addr (![x,y,r] i)))

theorem reply_ok (eq : Cost g q X u w h) (x y r : Fin m) :
    Cost g (reply q x y r) X (u,![x,y,r]) (w+9) h := by
  have hh := Cost.table (A := A) (v := ![x,y,r]) (p := fun i : Fin 3 => .addr (![x,y,r] i))
    (fun i => Cost.addr g X _)
  rw [Fintype.card_fin] at hh
  exact (eq.pair hh).weaken le_rfl (by simp)

def leave (k : ℕ) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) : Code (Desk d m k) (Emergence m) :=
  .keep (witnessF k σ hd)
    (reply (Short.plus (.seq .fst (incumbent d m k)) .snd) (σ 0) (σ 0) (σ 0))

def exitW (m k : ℕ) := witnessW m k + (m*7+9)
def exitH (k h : ℕ) := h + witnessH k h + 3

theorem leave_ok (e : Data g h z u D) (hc : Current a C b u D.flat)
    (hσ : ¬Tiny (window D.flat σ)) (hd : 6 ≤ d) :
    Yields g (leave k σ hd) (entry z u D) (Exposure a C b) (exitW m k) (exitH k h) := by
  obtain ⟨v,hv,hw⟩ := witness_ok e hσ hd
  have h₁ := Cost.fst (D := Point m) e.all v
  have h₂ := Cost.snd (A := Desk d m k) (B := Point m) (y := v) (entry z u D) hv.low
  have hu' := h₁.seq e.middle
  rw [max_self] at hu'
  have ha := Short.plus_ok hu' h₂
  exact ⟨_,(hv.keep (reply_ok ha (σ 0) (σ 0) (σ 0))).weaken le_rfl
    (by unfold exitH; omega),.inl (hc.witness hw)⟩

theorem final_ok (e : Data g h z u D) (hc : Current a C b u D.flat) (hg : Safe G D.flat)
    (hl : Local D.flat.lhs D.flat.mid D.flat.rhs (Support.all m))
    (hs : Solution D.flat x y r) :
    Yields g (reply (incumbent d m k) x y r) (entry z u D) (Exposure a C b) 9 h :=
  ⟨_,reply_ok e.middle _ _ _,hc.done hg hl hs⟩

end Rank2.Expose.Device

