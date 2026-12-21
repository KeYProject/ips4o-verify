KEY_JAR ?= tools/key-cli-3.1.0-dev.jar
CONTRACT_ORDER ?= contract-order.txt
JOBS ?= 1

VERIFY_PROOFS=python3 tools/verify-proofs.py --key-jar "$(KEY_JAR)" --contract-order "$(CONTRACT_ORDER)" --jobs "$(JOBS)"

default:
	@echo Available targets:
	@sed -n 's/^\([a-zA-Z_-]\+\):.*/   \1/p' Makefile

proofSettings:
	mkdir -p $${HOME}/.key
	cp proofIndependentSettings.props $${HOME}/.key
	touch $${HOME}/.key/proof-settings.props

overflow-run: proofSettings
	java -Dkey.contractOrder="$(CONTRACT_ORDER)" -jar $(KEY_JAR) prove src/main/key-overflow/project.key

run: proofSettings
	java -Dkey.contractOrder="$(CONTRACT_ORDER)" -jar $(KEY_JAR) prove src/main/key/project.key

compile:
	./gradlew compileJava

test:
	./gradlew test

constr-src:
	rm -rf src/main/java-constr
	cp -r src/main/java src/main/java-constr
	sed -i 's/no_state int bucketStart/int bucketStart/' src/main/java-constr/de/wiesler/BucketPointers.java
	sed -i 's/no_state int bucketSize/int bucketSize/' src/main/java-constr/de/wiesler/BucketPointers.java

constr-overflow-src:
	rm -rf src/main/java-constr-overflow
	cp -r src/main/java src/main/java-constr-overflow
	sed -i 's/no_state int bucketStart/int bucketStart/' src/main/java-constr-overflow/de/wiesler/BucketPointers.java
	sed -i 's/no_state int bucketSize/int bucketSize/' src/main/java-constr-overflow/de/wiesler/BucketPointers.java

check: check-methods check-constructors check-overflow-methods check-overflow-constructors

check-methods: proofSettings
	$(VERIFY_PROOFS) --proof-dir src/main/key \
		--forbid-contracts contracts/ignore.txt \
		--forbid-contracts contracts/constructors.txt

check-constructors: constr-src proofSettings
	$(VERIFY_PROOFS) --proof-dir src/main/key \
		--include-contracts contracts/constructors.txt

check-overflow-methods: proofSettings
	$(VERIFY_PROOFS) --proof-dir src/main/key-overflow \
		--forbid-contracts contracts/constructors.txt

check-overflow-constructors: constr-overflow-src proofSettings
	$(VERIFY_PROOFS) --proof-dir src/main/key-overflow \
		--include-contracts contracts/constructors.txt
