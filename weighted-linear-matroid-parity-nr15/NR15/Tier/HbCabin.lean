import NR15.Tier.HaWork
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Pins
namespace Roof
variable {i : J} {V : Type} [Fintype V] [DecidableEq V]
  {r : Visit F}


def Joined (a : Argument F) (z : Region) (f : ℕ → Option z.H)
    (c : Channels F IDs V (size a)) (tip : V → Fin (size a)) :=
  ∀ k v, test c k v →
    let b := pass a (c.pin k).val v
    match f (tip k).val with
    | none => branch b = false ∧ returned c k v (Double.tip b)
    | some y => Serves b (z.atNode y) (returned c k v)

structure Cabin (a : Argument F) (z : Region) (f : ℕ → Option z.H) (q : Return F → Prop) where
  prep : Work a z
  shape : Upper.Shape z.m (64*z.N) ((shortPage a).pool true F) ((shortPage a).pool false F)
  shares : Shares (shortPage a) z f
  V : Type
  [v : Fintype V]
  [d : DecidableEq V]
  c : Channels F IDs V (size a)
  tip : V → Fin (size a)
  job : Pins.Job (shortPage a) c tip (heavy a).data (count a) (pivot a) q
  actual : Groups.Distributes (shortPage a) c tip (heavy a).data (count a) 0
  links : Joined a z f c tip

attribute [instance] Cabin.v Cabin.d

abbrev Roofed (F : Type) [Field F] [DecidableEq F] :=
  {r : Visit F // Nonempty (Cabin (arrive r.arg) r.region r.links r.result)}

abbrev Decks (F : Type) [Field F] [DecidableEq F] := ↥(registry F) ⊕ Roofed F

def file (i : Decks F) : Visit F := Sum.elim Subtype.val Subtype.val i

def mount (F : Type) [Field F] [DecidableEq F] : Directory F (Decks F) where
  raw i := (file i).arg
  zone i := (file i).region
  ref i := (file i).links
  claim i := (file i).result

def books (F : Type) [Field F] [DecidableEq F] (s : ℝ) :
    Upper.Accounts F (Decks F) (Terminal F) where
  rows := Sum.elim (ledger (atlas F) s).rows (fun i => 4*i.val.region.m)
  width i := 64*(mount F |>.zone i).N
  prepaid := Sum.elim (fun _ => 0) (fun i => (shortPage (arrive i.val.arg)).n true)
  degree := Sum.elim (ledger (atlas F) s).degree (fun _ => 0)
  base := Sum.elim (Sum.elim (fun i => balance s i.val.region)
    (fun i => price s i.val.region ((shortPage (arrive i.val.arg)).n true)))
    (fun k => (count k.val:ℝ)+1)
  tip k := Double.tip k.val

def deck (i : ↥(registry F)) (e : 2 < s) :
    Upper.Layer (active (mount F) e) (books F s) (spec (mount F)) (.inl i) :=
  let a := (runner (w:=atlas F) in_budget (fun i => (in_origin i).some) e).layer i
  { V := a.V
    c := a.c
    tip := a.tip
    job := a.job
    actual := a.actual
    step := by
      intro k z t
      obtain ⟨u,b⟩ := a.step k z t
      rcases u with j|j
      · exact ⟨.inl (.inl j),b⟩
      exact ⟨.inr j,b⟩ }

def roof (i : Roofed F) (e : 2 < s) :
    Upper.Layer (active (mount F) e) (books F s) (spec (mount F)) (.inr i) :=
  let n := i.property.some
  { V := n.V
    c := n.c
    tip := n.tip
    job := n.job
    actual := n.actual
    step := by
      intro k v u
      let a := arrive i.val.arg
      let b := pass a (n.c.pin k).val v
      have q : (active (mount F) e).ask (.inr i) (n.tip k).val v = b := by
        refine Prod.ext ?_ rfl
        change (shortData a).2.2.1 ((shortPage a).owner (n.tip k).val) = _
        rw [n.job.owner]
        exact child_at (a:=a) (r:=NR15.Strip.fast (heavy a)) (n.c.pin k).isLt
      have l := n.links k v u
      dsimp only at l
      cases m : i.val.links (n.tip k).val with
      | none =>
        rw [m] at l
        refine ⟨.inr ⟨b,l.1⟩,q.symm,gate_pos _ _ _,Nat.zero_le _,?_,rfl,?_⟩
        · change (count a:ℝ)+1 ≤ Mid.price s i.val.region (i.val.links (n.tip k).val)
          rw [m,price_tip]
          exact add_le_add_left (Nat.cast_le.mpr n.prep.labels) _
        intro y p
        have t : y = Double.tip b := p
        exact t.symm ▸ l.2
      | some y =>
        rw [m] at l
        obtain ⟨j,d,r,g⟩ := l.found Set.Subset.rfl
        have k₀ := congrArg count d
        refine ⟨.inl (.inl j),d.trans q.symm,?_,?_,?_,k₀,g⟩
        · change ((atlas F).zone j).level < i.val.region.mid
          rw [r]
          exact i.val.region.descend (n.shares.parent _ _ m)
        · change 64*((atlas F).zone j).N ≤ 64*i.val.region.N
          rw [r]
          exact le_rfl
        change balance s ((atlas F).zone j) ≤ Mid.price s i.val.region (i.val.links (n.tip k).val)
        rw [r,m]
        exact price_cover _ _ _ }

def network (F : Type) [Field F] [DecidableEq F] (e : 2 < s) :
    Upper.Network (active (mount F) e) (books F s) (spec (mount F)) where
  layer
    | .inl i => deck i e
    | .inr i => roof i e
  leaf _ := rfl

end Roof
end NR53.Recovery.Book.Double
