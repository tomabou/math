import GeneralMatching.Walk.State

/-! 全遷移に共通する後半。対象部分木だけをたどって、価格と二つの予約表を更新する。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

def fromState (E : Context) (X : State) : Visit.From :=
  ((E.1.1,X.1.1),X.1.2.1.1,X.1.2.2.1,X.2.1.1)
def path (E : Context) (D : Change) := Visit.leaves E.1.1 E.1.2 D.2.2.1 D.2.2.2
def use (E : Context) (B : Site) (A : Reals) :=
  setup E.1.1 E.2.1 B.1.1 B.1.2 B.2.1 A
def pay (E : Context) (X : State) (D : Change) (A : Reals) (l : List ℕ) : State :=
  let t := refill (use E D.1.1 A) (D.1.2.1,X.2.1.2.2) D.2.1 l
  ((X.1.1,D.1.1),(A,t),D.1.2.2)
def install (E : Context) (X : State) (D : Change) (l : List ℕ) :=
  pay E X D (expose (fromState E X) l) (gather E.1.1 E.2.2 l)
def commit (E : Context) (X : State) (D : Change) :=
  install E X D (path E D)

def price (D : Change) (G : Network) (S : Nodes) :=
  D.2.1.length + S.card + amount G S + 1

def Route (n : ℕ) (G : Network) (ρ : Rings) (l : List ℕ) (S : Nodes) :=
  ∃ (F : Tree) (K : Cycles) (T : Nodes), Design F G K ∧ Hinges n F K ρ ∧ T ⊆ F.R ∧ Catalog T id l ∧ Parts S T F.tips

structure Shifted (E : Context) (G : Network) (d : ℕ) (X : State) (M : World)
    (D : Change) (N : World) (S : Nodes) : Prop where
  result : Foundation E G d X.1.1 D.1.1 D.1.2.2 N
  transfer : Bridge M.F M.s M.y M.g N.F N.s N.y N.g X.1.1 S
  table : ∀ f, Priority.Sync E.1.1 M.F.leaves (pin E.1.1 X.1.2.1.1) f X.2.1.2.1 →
    Priority.Sync E.1.1 N.F.leaves (pin E.1.1 D.1.1.1.1) f D.1.2.1
  small : ∀ i ∈ D.2.1, i < 2^E.1.1
  keep : ∀ i < 2^E.1.1, i ∉ D.2.1 → Unchanged M.F M.s M.y M.g N.F N.s N.y N.g i
  view : Route E.1.1 G D.2.2.1 D.2.2.2 S
  pays : Pays M.F M.s N.F N.s S D.2.1.length

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l r : List ℕ} {p : Ports}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}
variable {ρ : Rings}

theorem Route.ok (h : Route n G ρ l S) (sz : m = G.V.card) :
    Catalog S id (Visit.leaves n m ρ l) ∧
    Visit.P.leaves.time ((n,m),ρ,l) ≤ 1000*(n+1)*S.card+250*(n+1)+65 := by
  obtain ⟨F,K,T,d,w,sub,cat,p⟩ := h
  have le : S ⊆ F.leaves := fun i hi => by
    obtain ⟨_,_,a⟩ := p.mem.mp hi; exact (Tree.mem_tips.mp a).2
  exact leaves_ok d w sub cat p ((card_le_card le).trans_eq (by rw [d.leaves,sz]))

theorem Shifted.ok (p : Shifted E G d X M D N S) (z : Good E G d X M) (u : Resources E G) :
    Good E G d (commit E X D) N ∧
      3*rank E G (commit E X D) N + price D G S ≤ 3*rank E G X M := by
  obtain ⟨a,offset,vals,supply⟩ := z.funds
  have cat : Catalog S id (path E D) := (p.view.ok u.size).1
  have sub : S ⊆ G.V := p.result.scene.leaves ▸ p.transfer.sub
  have old : S ⊆ M.F.leaves := z.scene.leaves.symm ▸ sub
  have money (v) (hv : v ∈ N.F.leaves) :
      Trie.price E.1.1 (expose (fromState E X) (path E D)) v =
        newAmount M.F M.s X.1.1 a M.g S v :=
    expose_ok z.ready vals cat old (p.transfer.leaves ▸ hv)
  obtain ⟨r,inc⟩ := (p.result.engine u money).resume z.scene.toDesign supply
    p.transfer.toSpread (Visit.static _ _ _ _ _ _) p.table p.small p.keep (u.neighbours.gather_ok cat sub)
  rw [u.neighbours.gather_len cat sub] at inc
  exact ⟨⟨p.result,_,p.transfer.expose offset,money,r⟩,p.pays.spent p.transfer.toSpread
    p.result.scene.leaves inc⟩

end
end GM.Walk

