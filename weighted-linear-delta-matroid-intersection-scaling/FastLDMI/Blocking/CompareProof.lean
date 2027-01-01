import FastLDMI.Blocking.CompareSpec

namespace FastLDMI.Blocking.Root.Compare
variable {K : Type} [Field K] [DecidableEq K] {m n k price : ℕ} {s : Shape m}
  {d : Deck K k s} {lower : Query s}

set_option maxHeartbeats 1000000 in
theorem layer_ok (v : d.Valid) (ok : Correct d price lower)
    (h : 1000*(k+1)*(m+1) ≤ price) (b : Buffer K m n k) (t : Tails m n) (a : Flags n)
    (u : Duo n) (r : ℕ) (c : s.Labels × Colours m)
    (fuel : colours (List.finRange m) c.2 < r) (sound : (d.step b t a).Sound c) :
    Post (d.step b t a) price c u (layer lower d.flags b u r c) := by
  induction r generalizing c with
  | zero => omega
  | succ r ih =>
    have fee := local_le d.flags b u c.2 h
    rw [layer]
    simp only
    split
    · next hx =>
        have hx' := hx
        rw [Probe.rows_val] at hx'
        refine ⟨sound,fun _ => ?_,by simp,?_⟩
        · exact no_link (fun i l => ⟨(v.live i).mp l,by simp⟩) sound.2 hx'
        · simp only [Shape.demand,Nat.mul_add,Nat.mul_one]
          omega
    · next pair hx =>
        have pick := row_pick hx
        have child := ok c.1 pair sound.1
        have childCost := child.cost
        split
        · next path found =>
            refine ⟨⟨child.sound,sound.2⟩,by simp,?_,?_⟩
            · intro z eq
              cases eq
              exact ⟨child.path path found,pick⟩
            · rw [found] at childCost
              simp only [Shape.lights,Shape.demand,Shape.height,two_mul,Nat.mul_add,Nat.mul_one]
                at childCost ⊢
              omega
        · next failed =>
            let c' := merge c.2 pair.1 pair.2
            have same : d.reach.Sound c' := merge_sound sound.2
              ((v.live _).mpr pick.alive.1) ((v.live _).mpr pick.alive.2) (child.fail failed)
            have down : colours (List.finRange m) c' < colours (List.finRange m) c.2 :=
              colours_merge pick.member.1 pick.member.2 pick.diff
            have again := ih ((lower c.1 pair).value.1,c')
              (show colours (List.finRange m) c' < r by omega) ⟨child.sound,same⟩
            have eq : (Probe.joinCode (K := K)).val (c.2,pair) = c' :=
              Probe.joinCode_val _ _ _
            simp only [Term.run_eq,eq]
            refine ⟨again.sound,again.fail,again.path,?_⟩
            have pay := Nat.mul_le_mul_left price down
            have tail := again.cost
            rw [failed] at childCost
            change price*(colours (List.finRange m) c'+1) ≤ _ at pay
            simp only [Shape.lights,Shape.demand,two_mul,Nat.mul_add,Nat.mul_one,c']
              at pay tail childCost ⊢
            omega

theorem search_ok {D : Deck K k s} (v : D.Valid)
    (h : 1000*(k+1)*s.size ≤ price) : Correct D price (search D) := by
  induction D with
  | base l =>
    intro c u sound
    rw [search]
    exact start_ok l (by rw [Shape.size] at h; nlinarith) c u sound
  | @step m n sh d b t a ih =>
    have h' : 1000*(k+1)*sh.size ≤ price :=
      (Nat.mul_le_mul_left _ (Nat.le_add_right sh.size (n+1))).trans h
    have w := (Nat.mul_le_mul_left _ sh.width).trans h'
    intro c u sound
    rw [search]
    apply layer_ok v.1 (ih v.1 h') w b t a u (m+1) c _ sound
    simpa using Nat.lt_succ_of_le (colours_le (List.finRange m) c.2)

end FastLDMI.Blocking.Root.Compare
