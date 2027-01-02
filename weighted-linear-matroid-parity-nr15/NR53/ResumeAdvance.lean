import NR53.StrandLimit

/-! End-to-end order update using only the physical post-scan arrays. No target order or target activity table is supplied. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

def Restored (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (s : Pause F) (T : Finset ℕ)
    (c : w.ScanEnv) (C : ℕ) (z : (Log.Book × Reserve.Strand.Payload F) × ℕ) :=
  z.1.2 = Reserve.Strand.payload (c.source s) ∧
  ∃ U, Log.Shows (depthOf s) U z.1.1 y.dye y.ranksIn (w.nextOrder y v) ∧
    z.1.1.1.2 = (fileOf s).1.2 + #(extrasOf y v) ∧
    z.2+C*prepay (depthOf s) U ≤ C*(c.refresh + prepay (depthOf s) T)

structure Restorer (F : Type) [Field F] [DecidableEq F] where
  code : Code F (Reserve.Strand.Source F) (Log.Book × Reserve.Strand.Payload F)
  rate : ℕ
  pos : 0 < rate
  ok : ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
    {w : Look R x P} {c : w.ScanEnv} {u : c.Place}
    {s : Pause F} {v : Delayed.Desk F w.peel.Tops (Fin n)}
    {T : Finset ℕ} {t e j m l : ℕ}, Scanned u s v T t e j m l →
    ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts, logFactor n ≤ c.β →
    n ≤ 2^depthOf s → (fileOf s).1.2 + #(extrasOf y v) ≤ OrderTree.limit (depthOf s) →
    Restored y v s T c rate (code.run (c.source s))

theorem restorer (F : Type) [Field F] [DecidableEq F] : Nonempty (Restorer F) := by
  obtain ⟨p,A,q⟩ := Reserve.Strand.route_program F
  obtain ⟨b,B,f⟩ := Log.Renew.program F
  let K := A+B+1
  refine ⟨⟨p.seq ((Code.fst.seq (Log.Renew.chain b)).pair Code.snd),K,Nat.succ_pos _,?_⟩⟩
  intro n U H _ D R x P w c u s v T t e j m l z y h r a
  obtain ⟨v₁,b₁,b₂⟩ := z.queues y z.covers
  have q' := Cue.scale f (show B ≤ K by unfold K;omega)
  obtain ⟨W,x₁,x₂,x₃⟩ := z.renew y q' v₁ r a
  obtain ⟨g,i⟩ := q (c.source s)
  have f₁ := i.trans (Nat.mul_le_mul_right _ (show A ≤ K by unfold K;omega))
  dsimp only [Restored,Code.run]
  rw [g,z.route_eq h]
  simp only [zero_add,add_zero]
  refine ⟨True.intro,W,x₁,x₂,Cue.combine f₁ x₃ ?_⟩
  exact (Nat.add_le_add_left ((Nat.le_add_left ..).trans
    (Cue.charge_le b₁ b₂)) _).trans (z.cover_cost y)

/-! Recover all data required by the restorer via tuple projections from the original scan input and the pause. -/
section
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

def extract : Code F (Packet F × Pause F) (Reserve.Strand.Source F) :=
  let q : Code F (Packet F × Pause F) (ℕ × ℕ × ℕ) := (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .snd (.seq .fst .snd)))))))
  let hub : Code F (Packet F × Pause F) (Mem ℕ) := (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd .fst)))))
  let shape : Code F (Packet F × Pause F) Reserve.Strand.Shape :=
    .pair (.seq q .fst) (.pair (.seq q (.seq .snd .fst))
      (.pair (.seq q (.seq .snd .snd)) hub))
  .pair shape (.pair (.seq .snd (.seq .fst (.seq .fst .fst))) (.pair (.seq .fst (.seq .fst (.seq .snd (.seq .snd .fst)))) (.seq .snd (.seq .fst (.seq .snd .fst)))))

theorem extract_eq (r : c.chart.2.1 = (litData (hopBack x).1.1).2.1) (s : Pause F) :
    extract.run (c.pack tips roots,s) = (c.source s,0) := by
  change (((x.1.1.1.1.1.2,n,c.β,c.chart.2.1),s.1.1.1,c.events,s.1.2.1),0) = _
  rw [r]
  rfl

/-! Run the scan exactly once. Its paused state feeds the order normalizer and is retained for sparse queries. -/
def tandem (p : Code F (Packet F) (Pause F)) (b : Restorer F) :=
  (Code.id.pair p).seq (Code.snd.pair (extract.seq b.code))

theorem tandem_run (p : Code F (Packet F) (Pause F)) (b : Restorer F)
    (r : c.chart.2.1 = (litData (hopBack x).1.1).2.1) :
    let x₁ := p.run (c.pack tips roots)
    let x₂ := b.code.run (c.source x₁.1)
    (tandem p b).run (c.pack tips roots) = ((x₁.1,x₂.1),x₁.2+x₂.2) := by
  simp only [tandem,Code.run,zero_add,extract_eq r]

/-! Combine the two potential inequalities before telescoping. The permanent order tree is paid once. -/
def storage (w : Look R x P) (β h S : ℕ) (ρ : Fin n → ℕ) (q : Finset ℕ) :=
  prepay h q + wallet w β ρ*S

def renewal (M β d r S : ℕ) :=
  M + (fullBudget β d r + 240*(d+r+1))*S

theorem joined_cost {C K t u a b g v w f r s M : ℕ}
    (h : 0 < C) (k : 0 < K)
    (p : t+C*(b+w*s) ≤ C*((v+f)*s+a))
    (q : u+K*g ≤ K*(M+r*s+b)) :
    t+u+(C+K)*(g+w*s) ≤ (C+K)*(a+v*s+(M+(f+r)*s)) := by
  have x := Reserve.Bundle.rescale h p (Nat.le_add_right C K)
  have y := Reserve.Bundle.rescale k q (Nat.le_add_left K C)
  linarith only [x,y]

theorem renewal_bound (M β d r S : ℕ) :
    renewal M β d r S ≤ M + 43000*(d+r+1)*(β+1)^2*S := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  unfold fullBudget unitBudget
  have h := Nat.le_mul_of_pos_right (d+1+240*(d+r+1))
    (show 0 < (β+1)^2 by positivity)
  have g := Nat.mul_le_mul_right ((β+1)^2)
    (show 3871*d+42690*r+137+(d+1+240*(d+r+1)) ≤ 43000*(d+r+1) by
      linarith only [Nat.zero_le d, Nat.zero_le r])
  linarith only [h,g]

/-! A single net charge contains both the scan and the actual order update. -/
def changes (c : w.ScanEnv) := renewal x.1.1.1.1.1.2 c.β c.events.1 (ratePairs n x) c.speed

def fundsAt (c : w.ScanEnv) := storage w c.β c.height c.speed c.ρ c.allocated

def Advances (c : w.ScanEnv) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (C : ℕ) (g : Log.Book)
    (s : Pause F) (q : ℕ) :=
  ∃ T, Log.Shows c.height T g y.dye y.ranksIn (w.nextOrder y v) ∧
    g.1.2 = (fileOf s).1.2 + #(extrasOf y v) ∧
    q+C*storage y c.β c.height c.speed (w.nextOrder y v) T ≤ C*(c.fundsAt + c.changes)

theorem Scanned.advance (a : Scanned u s d₀ T t e j m l) (h : 0 < C)
    (f : τ+C*(prepay c.height T+wallet y c.β (w.nextOrder y d₀)*c.speed) ≤
      C*((wallet w c.β c.ρ+fullBudget c.β c.events.1 (ratePairs n x))*c.speed+
        prepay c.height c.allocated)) (b : Restorer F)
    (o : logFactor n ≤ c.β) (z : n ≤ 2^c.height)
    (room : c.tree.1.2+4*n ≤ OrderTree.limit c.height) :
    let r := b.code.run (c.source s)
    r.1.2 = Reserve.Strand.payload (c.source s) ∧
    Advances c y d₀ (C+b.rate) r.1.1 s (τ+r.2) := by
  obtain ⟨d,S,l₁,e₁,r₁⟩ := b.ok a y o (by rwa [a.depth])
    (by rw [a.depth];exact a.extend y room)
  rw [a.depth] at l₁ r₁
  refine ⟨d,S,l₁,e₁,?_⟩
  exact joined_cost h b.pos f r₁

end

end NR53.Front.Look.ScanEnv
