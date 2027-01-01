import FastLDMI.HI.Code.Dispatch

/-! # Time for deciding whether to contract or return a shortest path -/
set_option maxHeartbeats 1000000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "S" => Session T I R K
local notation "N" => size T I R
local notation "J" => Junction T I R K

def contractTime (p : J) := 3000*N +
  if p.1.board.owner p.2.2.2.1 = p.1.board.owner p.2.2.2.2.1 then
    if p.2.2.2.1 = p.2.2.2.2.1 then readyTime z K p else flatTime z K (toMerge K p)
  else 0

def contract : Plan z K
    (fun p : J => z.contract p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2) (contractTime z K) := by
  let p := Cell.input z K J
  let b := p.fst.use .board
  let c := p.snd.snd.snd.fst
  let g := p.snd.snd.snd.snd.fst
  let same := (b.owner c).eqV (b.owner g)
  let merge := (fuse z K).seq (coalesce z K) |>.use (.inL (B := Victory T I))
  let group := (c.eqV g).plan.branch (initTie z K) merge
  apply (same.plan.branch group (victory z K)).fit
  · intro x
    simp only [Schedule.contract,id_eq]
    split
    · split
      · simp only [readyTie]
        cases z.take x.1.board.used <;>
          cases x.1.board.firstStep z.axis x.2.2.2.2.2.1 x.2.2.2.1 <;> rfl
      rfl
    rfl
  intro x
  have pos : 0 < N := size.pos
  simp only [contractTime,id_eq,Atom.ticks]
  split
  · split <;> omega
  omega

variable {z K} {M : Mat (Axes T I) K} {s : Session T I R K}
    {u v c g : V T I R} {P Q : Finset (V T I R)}

theorem contract_bound (ok : Good z M s) (bound : s.round < N)
    (room : 2 * Fintype.card I < Fintype.card R)
    (hit : Encounter s.board s.round u v) (fork : Fork s.board u v c g P Q) :
    contractTime z K (s,u,v,c,g,P,Q) ≤
      1100000*(N + N*s.growth (z.contract s u v c g P Q)) := by
  by_cases same : s.board.owner c = s.board.owner g
  · have h : Joint s.board s.round u v c g P Q := ⟨ok.trees.toForest,hit,fork,same⟩
    by_cases ne : c = g
    · subst g
      obtain ⟨j,fresh,get,_⟩ := ok.spare room
      obtain ⟨f,hf,pf,first⟩ := firstStep_spec fork.left (h.nonempty rfl) z.axis
      simp only [contractTime,Schedule.contract,if_true,readyTime,get,first]
      let p : Binding T I R K := ((s,u,v,c,P ∪ Q),f,j)
      change 3000*N + (2000*N + tieTime z K p) ≤
        1100000*(N + N*s.growth (inl (tieReady K p)))
      have cost : tieTime z K p ≤ 1000000*(N+N*s.growth (inl (tieReady K p))) :=
        tie_bound ok bound h fresh hf pf
      omega
    simp only [contractTime,Schedule.contract,if_pos same,if_neg ne]
    let p : Merge T I R K := (s,u,v,c,P ∪ Q)
    change 3000*N + flatTime z K p ≤ 1100000*(N+N*s.growth (inl (flatReady K p)))
    have cost : flatTime z K p ≤ 50000*(N+N*s.growth (inl (flatReady K p))) :=
      flat_bound ok bound h ne
    omega
  simp only [contractTime,if_neg same]
  omega

end FastLDMI.HI.Code
