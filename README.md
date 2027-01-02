# Code files submitted to Cairn Commons

This is an archive of 74 files that Kyle McCormick submitted to [Cairn Commons](https://cairn-commons.com) as user `sierpinski`, from 14 to 31 December 2026:

- [68 binary constant-weight codes](constant-weight-codes/README.md)
- [6 spherical codes in dimension 22](spherical-codes/README.md)

It also holds the programs and write-ups for [two results on Radon numbers](radon-numbers/README.md), submitted on 31 December 2026 and 1 January 2027. Those are a different kind of work: no automatic checker has passed them, and they were unverified when added here. That folder has its own notes.

The same goes for [two results on approximate laws of small groups](approximate-laws/README.md), submitted on 1 and 2 January 2027, which also have their own folder and notes.

And for [a proof about duals of symmetric edge polytopes](gamma-positivity/README.md), submitted on 2 January 2027: it has its own folder and notes, and was unverified when added here.

**Everything below is about the 74 code files only.**

## What this is not

**This is not a list of records, and it does not claim that any file here is the best known.**

- **Record status is decided elsewhere.** The reference tables are kept by other people, and only they can confirm what the best known values are:
  - constant-weight codes: [Andries Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html)
  - spherical codes: [Henry Cohn's table](https://spherical-codes.org/) ([data archive](https://dspace.mit.edu/handle/1721.1/153543))
- **Anything here may be out of date.** Those tables change often. A file here may have been matched or beaten since, or even before, it was submitted.
- **Comparisons on the claim pages are snapshots.** Some claims on Cairn Commons mention a value listed in one of those tables on a certain day. Those remarks are the submitter's own, and they have not been rechecked for this repository.
- **No endorsement is implied.** Nothing here should be read as a sign that either table's maintainer has reviewed or accepted these files. Cairn Commons is a separate site and does not decide what goes into those tables.
- **No claim of priority, originality or optimality is made.** Other people may have had the same or better codes earlier, published or not.

If you need a current value, use the tables above, not this repository.

## What was checked

Each file passed the automatic checker on Cairn Commons. That check confirms the properties of the file itself: for example, that it holds 2,516 different words of length 27 and weight 11, any two at distance at least 8. It does not establish that the file is a record.

You can repeat the same kind of check here with Python 3.9 or later and nothing else:

    python3 check.py

It reads [claims.csv](claims.csv), which lists every file with its parameters, its Cairn claim and its SHA-256. The files are byte-for-byte the ones submitted.

## Credit

Most of these files build directly on other people's work. Many were made by starting from a published code and exchanging some of its words, often for a small gain.

- **Constant-weight codes:** 60 of the 68 claims cite one or more code files from Brouwer's site. Creators named in the claims: Mus'ab Banat, Jordan Boisclair, Sameer Hereiki, Colby Joyes, Eli Krenzke, Benjamin Meadows, Rafael Portugal Porto, Yair Nik Atala Ríos, Basma Smart, Warren Smith, Drake Stapleton and Jack Yuam. Some claims cite a file without naming its creator; Brouwer's site has the attribution.
- **Spherical codes:** all six are small numerical refinements of coordinates by Joseph Ryan Crawford.

The tables in each folder show which published files each claim cites. If a credit is missing or wrong, please open an issue.

## How they were made

The searches and checks were run with OpenAI ChatGPT and Codex (GPT-6) under Kyle McCormick's direction. The method for each code is described on its claim page. This repository was put together with Claude (Anthropic).

## Reuse

Cairn Commons publishes its content under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Since many files derive from published codes, please credit the original creators too.
