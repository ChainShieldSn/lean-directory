import LeanGuard

namespace LeanGuard

/-! ## Generic helpers -/

theorem done_some {α : Type} {a : α} {r : Bytes} {op : α} (h : done a r = some op) :
    op = a ∧ r = [] := by
  unfold done at h
  split at h
  next he =>
    simp only [Option.some.injEq] at h
    exact ⟨h.symm, he⟩
  next => cases h

theorem takeN_some {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  split at h
  next hle =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(List.take_append_drop w bs).symm, by simp [List.length_take, Nat.min_eq_left hle]⟩
  next => cases h

/-- Feed a known `readLE` result into a bind chain. -/
theorem bind_readLE_some {w : Nat} {r : Bytes} {n : Nat} {r' : Bytes} {β : Type}
    {g : Nat × Bytes → Option β} {b : β} (h : readLE w r = some (n, r'))
    (hf : Option.bind (readLE w r) g = some b) : g (n, r') = some b := by
  rw [h] at hf
  simpa using hf

/-- Feed a known `takeN` result into a bind chain. -/
theorem bind_takeN_some {w : Nat} {r : Bytes} {k : Bytes} {r' : Bytes} {β : Type}
    {g : Bytes × Bytes → Option β} {b : β} (h : takeN w r = some (k, r'))
    (hf : Option.bind (takeN w r) g = some b) : g (k, r') = some b := by
  rw [h] at hf
  simpa using hf

/-- Feed a known `decodeOptKey` result into a bind chain. -/
theorem bind_decodeOptKey_some {r : Bytes} {k : Option Pubkey} {r' : Bytes} {β : Type}
    {g : Option Pubkey × Bytes → Option β} {b : β} (h : decodeOptKey r = some (k, r'))
    (hf : Option.bind (decodeOptKey r) g = some b) : g (k, r') = some b := by
  rw [h] at hf
  simpa using hf

theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    show b.toNat + 256 * decLE bs < 256 ^ (bs.length + 1)
    rw [Nat.pow_succ']
    have := Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 256)
    omega

theorem encLE_decLE (k : Bytes) : encLE k.length (decLE k) = k := by
  induction k with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    show encLE (bs.length + 1) (b.toNat + 256 * decLE bs) = b :: bs
    have h1 : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [encLE, h1, h2, ih, UInt8.ofNat_toNat]

theorem readLE_some {w : Nat} {bs : Bytes} {n : Nat} {r : Bytes}
    (h : readLE w bs = some (n, r)) : bs = encLE w n ++ r ∧ n < 256 ^ w := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    obtain ⟨hbs, hk⟩ := takeN_some ht
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hn, hr⟩ := h
    subst hn
    subst hr
    refine ⟨?_, ?_⟩
    · rw [hbs, ← hk, encLE_decLE]
    · rw [← hk]
      exact decLE_lt k

/-! ## Per-decoder canonicality -/

theorem decodeOptKey_canonical {r1 : Bytes} {k : Option Pubkey} {r2 : Bytes}
    (h : decodeOptKey r1 = some (k, r2)) :
    (k = none ∧ r1 = 0 :: r2) ∨
    (∃ key, k = some key ∧ r1 = 1 :: key ++ r2 ∧ key.length = 32) := by
  unfold decodeOptKey at h
  split at h
  next r =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, rfl⟩
  next r =>
    cases ht : takeN 32 r with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨key, r'⟩ := p
      obtain ⟨hd, hk⟩ := takeN_some ht
      simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨key, rfl, by simp [hd], hk⟩
  next => cases h

theorem decodeSystem_canonical {d : Bytes} {op : Op} (h : decodeSystem d = some op) :
    op.kind = .system ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeSystem at h
  split at h
  next r =>
    cases hr : readLE 8 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨n, r'⟩ := p
      have h1 : done (Op.sysTransfer n) r' = some op := bind_readLE_some hr h
      obtain ⟨rfl, rfl⟩ := done_some h1
      obtain ⟨hd, hn⟩ := readLE_some hr
      refine ⟨rfl, by simpa [Op.WellFormed] using hn, ?_⟩
      simp [encodeOp, hd]
  next => cases h

theorem decodeToken_canonical {d : Bytes} {op : Op} (h : decodeToken d = some op) :
    op.kind = .token ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeToken at h
  split at h
  next r =>
    cases hr : readLE 8 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨a, r1⟩ := p
      have h1 : done (Op.tokTransfer a) r1 = some op := bind_readLE_some hr h
      obtain ⟨rfl, rfl⟩ := done_some h1
      obtain ⟨hd, ha⟩ := readLE_some hr
      refine ⟨rfl, by simpa [Op.WellFormed] using ha, ?_⟩
      simp [encodeOp, hd]
  next r =>
    cases hr : readLE 8 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨a, r1⟩ := p
      have h1 := bind_readLE_some hr h
      cases hr1 : readLE 1 r1 with
      | none => simp [hr1] at h1
      | some q =>
        obtain ⟨dd, r2⟩ := q
        have h2 : done (Op.tokTransferChecked a dd) r2 = some op := bind_readLE_some hr1 h1
        obtain ⟨rfl, rfl⟩ := done_some h2
        obtain ⟨hd, ha⟩ := readLE_some hr
        obtain ⟨hd1, hdd⟩ := readLE_some hr1
        refine ⟨rfl, by simpa [Op.WellFormed] using And.intro ha hdd, ?_⟩
        simp [encodeOp, hd, hd1]
  next r =>
    cases hr : readLE 8 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨a, r1⟩ := p
      have h1 : done (Op.tokApprove a) r1 = some op := bind_readLE_some hr h
      obtain ⟨rfl, rfl⟩ := done_some h1
      obtain ⟨hd, ha⟩ := readLE_some hr
      refine ⟨rfl, by simpa [Op.WellFormed] using ha, ?_⟩
      simp [encodeOp, hd]
  next r =>
    cases hr : readLE 8 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨a, r1⟩ := p
      have h1 := bind_readLE_some hr h
      cases hr1 : readLE 1 r1 with
      | none => simp [hr1] at h1
      | some q =>
        obtain ⟨dd, r2⟩ := q
        have h2 : done (Op.tokApproveChecked a dd) r2 = some op := bind_readLE_some hr1 h1
        obtain ⟨rfl, rfl⟩ := done_some h2
        obtain ⟨hd, ha⟩ := readLE_some hr
        obtain ⟨hd1, hdd⟩ := readLE_some hr1
        refine ⟨rfl, by simpa [Op.WellFormed] using And.intro ha hdd, ?_⟩
        simp [encodeOp, hd, hd1]
  next r =>
    cases hr : readLE 1 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨t, r1⟩ := p
      have h1 := bind_readLE_some hr h
      cases hk : decodeOptKey r1 with
      | none => simp [hk] at h1
      | some q =>
        obtain ⟨k, r2⟩ := q
        have h2 : done (Op.tokSetAuthority t k) r2 = some op := bind_decodeOptKey_some hk h1
        obtain ⟨rfl, rfl⟩ := done_some h2
        obtain ⟨hd, ht⟩ := readLE_some hr
        obtain (⟨hk0, hd1⟩ | ⟨key, hk1, hd1, hlen⟩) := decodeOptKey_canonical hk
        · subst hk0
          refine ⟨rfl, ⟨by simpa [Op.WellFormed] using ht, by simp⟩, ?_⟩
          simp [encodeOp, hd, hd1]
        · subst hk1
          refine ⟨rfl, ⟨by simpa [Op.WellFormed] using ht, ?_⟩, ?_⟩
          · intro key' hk'
            simp only [Option.some.injEq] at hk'
            subst hk'
            exact hlen
          · simp [encodeOp, hd, hd1]
  next r =>
    have h1 : done Op.tokClose r = some op := h
    obtain ⟨rfl, rfl⟩ := done_some h1
    exact ⟨rfl, trivial, rfl⟩
  next r =>
    cases hr : readLE 8 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨a, r1⟩ := p
      have h1 : done (Op.tokBurn a) r1 = some op := bind_readLE_some hr h
      obtain ⟨rfl, rfl⟩ := done_some h1
      obtain ⟨hd, ha⟩ := readLE_some hr
      refine ⟨rfl, by simpa [Op.WellFormed] using ha, ?_⟩
      simp [encodeOp, hd]
  next r =>
    cases hr : readLE 8 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨a, r1⟩ := p
      have h1 := bind_readLE_some hr h
      cases hr1 : readLE 1 r1 with
      | none => simp [hr1] at h1
      | some q =>
        obtain ⟨dd, r2⟩ := q
        have h2 : done (Op.tokBurnChecked a dd) r2 = some op := bind_readLE_some hr1 h1
        obtain ⟨rfl, rfl⟩ := done_some h2
        obtain ⟨hd, ha⟩ := readLE_some hr
        obtain ⟨hd1, hdd⟩ := readLE_some hr1
        refine ⟨rfl, by simpa [Op.WellFormed] using And.intro ha hdd, ?_⟩
        simp [encodeOp, hd, hd1]
  next => cases h

theorem decodeAta_canonical {d : Bytes} {op : Op} (h : decodeAta d = some op) :
    op.kind = .ata ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeAta at h
  split at h
  next =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
  next => cases h

theorem decodeComputeBudget_canonical {d : Bytes} {op : Op}
    (h : decodeComputeBudget d = some op) :
    op.kind = .computeBudget ∧ op.WellFormed ∧ encodeOp op = d := by
  unfold decodeComputeBudget at h
  split at h
  next r =>
    cases hr : readLE 4 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨u, r1⟩ := p
      have h1 : done (Op.cuLimit u) r1 = some op := bind_readLE_some hr h
      obtain ⟨rfl, rfl⟩ := done_some h1
      obtain ⟨hd, hu⟩ := readLE_some hr
      refine ⟨rfl, by simpa [Op.WellFormed] using hu, ?_⟩
      simp [encodeOp, hd]
  next r =>
    cases hr : readLE 8 r with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨u, r1⟩ := p
      have h1 : done (Op.cuPrice u) r1 = some op := bind_readLE_some hr h
      obtain ⟨rfl, rfl⟩ := done_some h1
      obtain ⟨hd, hu⟩ := readLE_some hr
      refine ⟨rfl, by simpa [Op.WellFormed] using hu, ?_⟩
      simp [encodeOp, hd]
  next => cases h

theorem decodeEsc_canonical {d : Bytes} {e : EscOp} (h : decodeEsc d = some e) :
    (Op.esc e).kind = .escrow ∧ (Op.esc e).WellFormed ∧ encodeOp (Op.esc e) = d := by
  unfold decodeEsc at h
  split at h
  next r =>
    cases ht : takeN 284 r with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨a, r1⟩ := p
      have h1 : done (EscOp.openEscrow a) r1 = some e := bind_takeN_some ht h
      obtain ⟨rfl, rfl⟩ := done_some h1
      obtain ⟨hd, ha⟩ := takeN_some ht
      refine ⟨rfl, ?_, ?_⟩
      · simpa [Op.WellFormed] using ha
      · simp [encodeOp, hd]
  next r =>
    cases ht : takeN 32 r with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨k, r1⟩ := p
      have h1 : done (EscOp.commit k) r1 = some e := bind_takeN_some ht h
      obtain ⟨rfl, rfl⟩ := done_some h1
      obtain ⟨hd, hk⟩ := takeN_some ht
      refine ⟨rfl, ?_, ?_⟩
      · simpa [Op.WellFormed] using hk
      · simp [encodeOp, hd]
  next r =>
    cases h1 : takeN 32 r with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨ph, r1⟩ := p1
      have hh1 := bind_takeN_some h1 h
      cases h2 : takeN 32 r1 with
      | none => simp [h2] at hh1
      | some p2 =>
        obtain ⟨pay, r2⟩ := p2
        have hh2 := bind_takeN_some h2 hh1
        cases h3 : takeN 32 r2 with
        | none => simp [h3] at hh2
        | some p3 =>
          obtain ⟨salt, r3⟩ := p3
          have hh3 := bind_takeN_some h3 hh2
          cases h4 : readLE 4 r3 with
          | none => simp [h4] at hh3
          | some p4 =>
            obtain ⟨n, r4⟩ := p4
            have hh4 := bind_readLE_some h4 hh3
            cases h5 : takeN n r4 with
            | none => simp [h5] at hh4
            | some p5 =>
              obtain ⟨pr, r5⟩ := p5
              have hh5 := bind_takeN_some h5 hh4
              cases h6 : takeN 105 r5 with
              | none => simp [h6] at hh5
              | some p6 =>
                obtain ⟨pv, r6⟩ := p6
                have hh6 : done (EscOp.release ph pay salt pr pv) r6 = some e := bind_takeN_some h6 hh5
                obtain ⟨rfl, rfl⟩ := done_some hh6
                obtain ⟨hd1, hph⟩ := takeN_some h1
                obtain ⟨hd2, hpay⟩ := takeN_some h2
                obtain ⟨hd3, hsalt⟩ := takeN_some h3
                obtain ⟨hd4, hn⟩ := readLE_some h4
                obtain ⟨hd5, hpr⟩ := takeN_some h5
                obtain ⟨hd6, hpv⟩ := takeN_some h6
                have hpr32 : pr.length < 2 ^ 32 := by rw [hpr]; simpa using hn
                refine ⟨rfl, ?_, ?_⟩
                · simpa [Op.WellFormed] using ⟨hph, hpay, hsalt, hpr32, hpv⟩
                · simp [encodeOp, hd1, hd2, hd3, hd4, hd5, hd6, hpr]
  next =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
  next =>
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
  next r =>
    cases ht : takeN 32 r with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨k, r1⟩ := p
      have h1 : done (EscOp.rotateAttestor k) r1 = some e := bind_takeN_some ht h
      obtain ⟨rfl, rfl⟩ := done_some h1
      obtain ⟨hd, hk⟩ := takeN_some ht
      refine ⟨rfl, ?_, ?_⟩
      · simpa [Op.WellFormed] using hk
      · simp [encodeOp, hd]
  next => cases h

end LeanGuard

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system => exact decodeSystem_canonical h
  | token => exact decodeToken_canonical h
  | computeBudget => exact decodeComputeBudget_canonical h
  | escrow =>
    unfold decodeOp at h
    cases he : decodeEsc d with
    | none => simp [he] at h
    | some e =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst h
      exact decodeEsc_canonical he
  | ata => exact decodeAta_canonical h
  | memo =>
    unfold decodeOp at h
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
