import FastLDMI.Tier.Trial.Lines

/-! # All branch trials on the actual output -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}

variable {t : Policy} {x : Traverse.State V K} {U : Store V K} {Y : Bin V K}
  {w : Report V K r.len} {p q a₀ b₀ : ℕ} {es : List (Traverse.Entry V K)}


structure AtEvent (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    (X : Square K m k) (i : Fin k) (Z : Square K m k) : Prop where
  alt : Alt Z
  reserved : Reserve Z ∅ (i.val+1)
  body : X = applyList Z (Stream.body r e F (i.val+1) i.isLt)

structure Ready (e : V ≃ Fin m) (F : Jobs V K k)
    (X : Square K m k) (i : Fin k) (Z : Square K m k) : Prop where
  iso : Iso (tested e F i Z)
  shadow : ∃ T, Shadow (Trial.region e (F i)) (ticket F i) X T
    (turn K {e (F i).item.hub} * tested e F i Z)

theorem AtEvent.prepared (t : AtEvent r e F G₀ i₀ G₁)
    (a : ∀ i, Good (F i)) (n : Ordered F) :
    Trial.Ready e F G₀ i₀ G₁ := by
  obtain ⟨T,v⟩ := launch r e F i₀ a n t.alt t.reserved
  rw [← t.body] at v
  have y := (turn_iso K {e (F i₀).item.hub}).mul v.pull.iso
  rw [← Matrix.mul_assoc,turn_twice,Matrix.one_mul] at y
  exact ⟨y,T,v⟩

theorem extract_trial (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    {R : Matrix V V K} (g : Alt R) (a : ∀ i, Good (F i)) (n : Ordered F)
    (D : ℕ → Square K m k → Prop) (z : D k (Stream.seed (k+k) e R).val)
    (p : ∀ (i : Fin k) {G₀ : Square K m k},
      D (i.val+1) G₀ → D i.val (applyList G₀ (slice r e F i)))
    (i : Fin k) :
    ∃ Z, D (i.val+1) Z ∧ AtEvent r e F (result r e F R) i Z ∧
      Trial.Ready e F (result r e F R) i Z := by
  obtain ⟨Z,h,q,t,b⟩ := preceding r e F i a D p k le_rfl i.isLt z
    (seed_alt _ e g) (seed_reserve _ _ _)
  have w : AtEvent r e F (result r e F R) i Z := ⟨q,t,b⟩
  exact ⟨Z,h,w,w.prepared a n⟩

theorem prepared (t₀ : Output r t U Y a₀ b₀ x w p q) :
    (∀ i, Good (w.events i)) ∧ Ordered w.events := by
  rw [t₀.records]
  exact ⟨fun i => Path.records t₀.walk _ (w.tape.get_mem i),
    List.pairwise_iff_get.mp (Path.nested t₀.walk)⟩

theorem trials (t₀ : Output r t U Y a₀ b₀ x w p q) (g : Alt U.B) (i : Fin w.tape.length) :
    ∃ Z, AtEvent r w.axis w.events w.matrix i Z ∧
      Trial.Ready w.axis w.events w.matrix i Z := by
  obtain ⟨a,n⟩ := prepared t₀
  obtain ⟨Z,_,v,h⟩ := extract_trial r w.axis w.events g a n
    (fun _ _ => True) trivial (fun _ _ _ => trivial) i
  rw [t₀.material]
  exact ⟨Z,v,h⟩

omit [Fintype V] in
theorem Ready.kernel (w : Trial.Ready e F G₀ i₀ G₁)
    {D J : Finset (Fin m)} {h : Fin m} (p : ∀ j ∈ D, e.symm j ∈ (F i₀).item.scope)
    (q : Shows (tested e F i₀ G₁ * graph D 0) J) (a : Single (e (F i₀).item.hub) J h) :
    OneLine (Pending.decode G₀) (ticket F i₀) D := by
  obtain ⟨_,v⟩ := w.shadow
  exact v.one p w.iso q a

end
end FastLDMI.Tier.Trial
